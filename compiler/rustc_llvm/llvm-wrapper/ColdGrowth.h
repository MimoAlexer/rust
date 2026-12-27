#pragma once

#include "llvm/Analysis/AssumptionCache.h"
#include "llvm/Analysis/InlineCost.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/ScalarEvolution.h"
#include "llvm/Analysis/TargetLibraryInfo.h"
#include "llvm/Analysis/TargetTransformInfo.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/PatternMatch.h"
#include "llvm/IR/ValueHandle.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Support/KnownBits.h"
#include "llvm/Transforms/Utils/Cloning.h"
#include "llvm/Transforms/Utils/LoopPeel.h"
#include "llvm/Transforms/Utils/LoopUtils.h"
namespace {
using namespace llvm;

namespace cold_growth {

bool allowed(const Function &F) {
  if (F.isDeclaration() || F.hasOptNone() || F.hasOptSize() ||
      F.hasFnAttribute(Attribute::Naked) ||
      F.hasFnAttribute(Attribute::StrictFP) ||
      F.hasFnAttribute(Attribute::ReturnsTwice) || F.hasProfileData() ||
      F.hasGC() || F.isPresplitCoroutine() || F.getSubprogram())
    return false;
  for (Attribute A : F.getAttributes().getFnAttrs())
    if (A.isEnumAttribute() && Attribute::getNameFromAttrKind(A.getKindAsEnum())
                                   .starts_with("sanitize_"))
      return false;
  return true;
}

bool canSpecialize(CallBase &C, FunctionAnalysisManager &AM) {
  auto *F = C.getCalledFunction();
  if (!F || F == C.getFunction() || !F->hasLocalLinkage() ||
      !F->hasFnAttribute(Attribute::Cold) || !allowed(*F) || F->isVarArg() ||
      F->getInstructionCount() > 64 || F->hasFnAttribute(Attribute::NoInline) ||
      C.isNoInline() || C.hasOperandBundles() || C.isMustTailCall() ||
      C.isConvergent() || C.cannotDuplicate() ||
      C.hasFnAttr(Attribute::ReturnsTwice) || !isInlineViable(*F).isSuccess())
    return false;
  auto &TTI = AM.getResult<TargetIRAnalysis>(*F);
  auto Decision = getAttributeBasedInliningDecision(
      C, F, TTI, [&](Function &G) -> const TargetLibraryInfo & {
        return AM.getResult<TargetLibraryAnalysis>(G);
      });
  return (!Decision || Decision->isSuccess()) &&
         TTI.areInlineCompatible(C.getFunction(), F);
}

// Recognize a small nested loop whose first iteration tests a fresh
// stack-local limit against its zero-based induction variable.
unsigned count(Loop &L, CallBase &Growth) {
  auto *H = L.getHeader(), *Pre = L.getLoopPreheader(),
       *Latch = L.getLoopLatch();
  if (!Pre || !Latch || H == Latch || Latch->isEHPad() ||
      Growth.getParent()->getSinglePredecessor() != H)
    return 0;
  auto *Check = dyn_cast<CondBrInst>(H->getTerminator());
  auto *End = dyn_cast<CondBrInst>(Latch->getTerminator());
  if (!Check || !End)
    return 0;
  auto *Guard = dyn_cast<ICmpInst>(Check->getCondition());
  auto *Trip = dyn_cast<ICmpInst>(End->getCondition());
  if (!Guard || !Trip || !Guard->isEquality() || !Trip->isEquality() ||
      Check->getSuccessor(Guard->getPredicate() != ICmpInst::ICMP_EQ) !=
          Growth.getParent() ||
      End->getSuccessor(Trip->getPredicate() == ICmpInst::ICMP_EQ) != H)
    return 0;
  Value *A = Guard->getOperand(0), *B = Guard->getOperand(1);
  if (isa<PHINode>(A))
    std::swap(A, B);
  auto *Limit = dyn_cast<LoadInst>(A);
  auto *IV = dyn_cast<PHINode>(B);
  auto stepsFromZero = [&](PHINode *P) {
    if (!P || P->getParent() != H || !P->getType()->isIntegerTy() ||
        !PatternMatch::match(P->getIncomingValueForBlock(Pre),
                             PatternMatch::m_Zero()))
      return false;
    auto *Inc = dyn_cast<BinaryOperator>(P->getIncomingValueForBlock(Latch));
    return Inc && Inc->getOpcode() == Instruction::Add &&
           Inc->hasNoUnsignedWrap() && Inc->getOperand(0) == P &&
           PatternMatch::match(Inc->getOperand(1), PatternMatch::m_One());
  };
  if (!Limit || !Limit->isSimple() || Limit->getParent() != H ||
      !isa<AllocaInst>(Limit->getPointerOperand()) || !stepsFromZero(IV) ||
      !L.isLoopInvariant(Trip->getOperand(1)))
    return 0;
  // The trip test may use a second zero-based counter, often incremented
  // before the test rather than after it.
  Value *Counter = Trip->getOperand(0);
  bool Post = Counter != IV;
  if (Post) {
    auto *Next = dyn_cast<BinaryOperator>(Counter);
    auto *P = Next ? dyn_cast<PHINode>(Next->getOperand(0)) : nullptr;
    if (!stepsFromZero(P) || P->getIncomingValueForBlock(Latch) != Next)
      return 0;
  }
  if (!llvm::any_of(*Pre, [&](Instruction &I) {
        auto *S = dyn_cast<StoreInst>(&I);
        return S && S->isSimple() &&
               S->getPointerOperand() == Limit->getPointerOperand() &&
               S->getValueOperand()->getType() == IV->getType() &&
               PatternMatch::match(S->getValueOperand(),
                                   PatternMatch::m_Zero());
      }))
    return 0;
  uint64_t Max = computeKnownBits(Trip->getOperand(1), H->getDataLayout())
                     .getMaxValue()
                     .getLimitedValue();
  if (Max >= 32)
    return 0;
  return std::min<uint64_t>(Post ? Max : Max + 1, 16);
}

bool optimize(Loop &L, FunctionAnalysisManager &AM, LoopInfo &LI) {
  if (!L.isInnermost() || !L.getParentLoop() || L.getNumBlocks() > 6 ||
      !L.isLoopSimplifyForm() || L.getLoopID() || !L.isSafeToClone() ||
      !canPeel(&L))
    return false;
  Function *F = L.getHeader()->getParent();
  CallBase *Guarded = nullptr;
  unsigned Cost = 0;
  for (auto *B : L.blocks()) {
    if (B->hasAddressTaken() || B->isEHPad())
      return false;
    for (auto &I : *B) {
      if (++Cost > 48 || isa<AllocaInst>(I))
        return false;
      auto *C = dyn_cast<CallBase>(&I);
      if (!C || isa<AssumeInst, NoAliasScopeDeclInst>(C))
        continue;
      if (Guarded || !canSpecialize(*C, AM))
        return false;
      Guarded = C;
    }
  }
  if (!Guarded || !Guarded->getCalledFunction()->hasOneUse())
    return false;
  auto &SE = AM.getResult<ScalarEvolutionAnalysis>(*F);
  unsigned N = count(L, *Guarded);
  if (N < 2 || N * Cost > 512)
    return false;
  auto &DT = AM.getResult<DominatorTreeAnalysis>(*F);
  auto &AC = AM.getResult<AssumptionAnalysis>(*F);
  auto *Target = Guarded->getCalledFunction();
  ValueToValueMapTy Map;
  formLCSSA(L, DT, &LI, &SE);
  peelLoop(&L, N, false, &LI, &SE, DT, &AC, true, Map);
  SmallVector<WeakTrackingVH> Sites;
  for (User *U : Target->users())
    if (auto *C = dyn_cast<CallBase>(U);
        C && C->getFunction() == F && C->getCalledFunction() == Target)
      Sites.emplace_back(C);

  // The peeled copies still contain the original branches and exceptional
  // exits. Inlining lets ordinary optimizations remove provably dead growth.
  for (auto &Site : Sites) {
    auto *C = dyn_cast_or_null<CallBase>(static_cast<Value *>(Site));
    if (!C || C->getCalledFunction() != Target || !canSpecialize(*C, AM))
      continue;
    InlineFunctionInfo IFI;
    if (!InlineFunction(*C, IFI, true).isSuccess())
      continue;
    for (auto *Child : IFI.InlinedCallSites) {
      if (!canSpecialize(*Child, AM))
        continue;
      InlineFunctionInfo Next;
      InlineFunction(*Child, Next, true);
      break;
    }
  }
  return true;
}
} // namespace cold_growth
struct ColdGrowth : OptionalPassInfoMixin<ColdGrowth> {
  PreservedAnalyses run(Module &M, ModuleAnalysisManager &AM) {
    auto &FAM =
        AM.getResult<FunctionAnalysisManagerModuleProxy>(M).getManager();
    bool Changed = false;
    for (auto &F : M) {
      if (!cold_growth::allowed(F) || F.getInstructionCount() > 2048)
        continue;
      auto &LI = FAM.getResult<LoopAnalysis>(F);
      for (auto *L : LI.getLoopsInPreorder()) {
        if (!cold_growth::optimize(*L, FAM, LI))
          continue;
        FAM.invalidate(F, PreservedAnalyses::none());
        Changed = true;
        break;
      }
    }
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};
} // namespace
