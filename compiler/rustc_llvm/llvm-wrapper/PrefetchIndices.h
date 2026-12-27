#pragma once

#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/SimplifyQuery.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/PassManager.h"
#include "llvm/Passes/PassBuilder.h"

namespace {
using namespace llvm;

// Collect a small nonlinear address computation depending on one integer
// induction variable. Reject any expression needing extra memory reads.
struct AddressExpr {
  PHINode *State = nullptr;
  SmallVector<BinaryOperator *, 16> Ops;
  bool collect(Value *V, unsigned Depth = 0) {
    if (Depth > 16 || !V->getType()->isIntegerTy(64))
      return false;
    if (isa<ConstantInt>(V))
      return true;
    if (auto *P = dyn_cast<PHINode>(V)) {
      if (State && P != State)
        return false;
      State = P;
      return true;
    }
    auto *I = dyn_cast<BinaryOperator>(V);
    if (!I)
      return false;
    if (is_contained(Ops, I))
      return true;
    auto *C = dyn_cast<ConstantInt>(I->getOperand(1));
    switch (I->getOpcode()) {
    case Instruction::Add:
    case Instruction::Sub:
    case Instruction::Mul:
    case Instruction::And:
    case Instruction::Or:
    case Instruction::Xor:
      break;
    case Instruction::Shl:
    case Instruction::LShr:
      if (!C || C->getZExtValue() >= 64)
        return false;
      break;
    case Instruction::UDiv:
    case Instruction::URem:
      if (!C || C->isZero())
        return false;
      break;
    default:
      return false;
    }
    if (!collect(I->getOperand(0), Depth + 1) ||
        !collect(I->getOperand(1), Depth + 1))
      return false;
    Ops.push_back(I);
    return Ops.size() <= 16;
  }

  // The prediction can run past the last iteration. Rebuild only total
  // integer operations, without nsw, nuw, exact or other poison flags.
  Value *evaluate(IRBuilder<> &B, Value *Input, Value *Last) {
    SmallDenseMap<Value *, Value *, 16> Values;
    Values[State] = Input;
    auto lookup = [&](Value *V) {
      return isa<ConstantInt>(V) ? V : Values.lookup(V);
    };
    for (auto *I : Ops) {
      auto *Result = B.CreateBinOp(I->getOpcode(), lookup(I->getOperand(0)),
                                   lookup(I->getOperand(1)));
      if (I == Last)
        return Result;
      Values[I] = Result;
    }
    llvm_unreachable("unknown address component");
  }
};

bool prefetchIndex(GetElementPtrInst &G, Loop &L, const DominatorTree &DT) {
  if (!G.getType()->isPointerTy() ||
      !G.getPointerOperand()->getType()->isPointerTy() ||
      G.getNumIndices() != 1 || G.getAddressSpace() != 0 || !G.isInBounds() ||
      !G.hasNoUnsignedWrap())
    return false;
  auto *Index = dyn_cast<BinaryOperator>(G.getOperand(1));
  if (!Index || !Index->getType()->isIntegerTy(64) ||
      Index->getOpcode() != Instruction::And)
    return false;

  // Require a direct allocation result and a mask that bounds the offset of
  // every possible prediction, independent of any dynamic loop or index guard.
  auto *Base = dyn_cast<CallInst>(G.getPointerOperand());
  auto *Mask = dyn_cast<ConstantInt>(Index->getOperand(1));
  const auto &DL = G.getModule()->getDataLayout();
  TypeSize Size = DL.getTypeAllocSize(G.getSourceElementType());
  if (!Base || !Base->getCalledFunction() ||
      !Base->hasRetAttr(Attribute::NoAlias) ||
      (Base->getCalledFunction()->getAttributes().getAllocKind() &
       AllocFnKind::Alloc) == AllocFnKind::Unknown ||
      !Mask || Mask->getZExtValue() < 65536 || Size.isScalable() || !Size ||
      Size > 64 ||
      Mask->getZExtValue() >=
          Base->getRetDereferenceableOrNullBytes() / Size.getFixedValue() ||
      !isGuaranteedNotToBeUndefOrPoison(Base) ||
      !isKnownNonZero(Base, SimplifyQuery(DL, &DT, nullptr, &G)))
    return false;

  // The original load witnesses that the allocation is live here. Its
  // address must be in the same record, with no intervening effects.
  Value *Address = &G;
  auto *Use = G.getNextNode();
  uint64_t Offset = 0;
  if (auto *Field = dyn_cast_or_null<GetElementPtrInst>(Use)) {
    if (Field->getPointerOperand() != &G || !Field->isInBounds() ||
        !Field->hasNoUnsignedWrap() || !Field->getType()->isPointerTy() ||
        Field->getNumIndices() != 1 ||
        !Field->getSourceElementType()->isIntegerTy(8))
      return false;
    auto *C = dyn_cast<ConstantInt>(Field->getOperand(1));
    if (!C || C->getBitWidth() != 64 ||
        C->getZExtValue() >= Size.getFixedValue())
      return false;
    Offset = C->getZExtValue();
    Address = Field;
    Use = Field->getNextNode();
  }
  auto *Load = dyn_cast_or_null<LoadInst>(Use);
  if (!Load || !Load->isSimple() || Load->getPointerOperand() != Address)
    return false;
  auto Bytes = DL.getTypeStoreSize(Load->getType());
  if (Bytes.isScalable() || !Bytes ||
      Bytes.getFixedValue() > Size.getFixedValue() - Offset)
    return false;

  AddressExpr Expr;
  if (!Expr.collect(Index) || !Expr.State ||
      Expr.State->getParent() != L.getHeader() ||
      !llvm::any_of(Expr.Ops, [](auto *I) {
        return I->getOpcode() == Instruction::Xor ||
               I->getOpcode() == Instruction::Mul;
      }))
    return false;

  // Loop rotation or splitting can leave a second phi at the parent header.
  SmallVector<PHINode *, 2> Phis{Expr.State};
  BinaryOperator *Step = nullptr;
  Value *Seed = nullptr;
  BasicBlock *Init = nullptr;
  Loop *Current = &L;
  for (unsigned j = 0; j < Phis.size(); ++j) {
    auto *P = Phis[j];
    auto *Latch = Current->getLoopLatch();
    Init = Current->getLoopPredecessor();
    if (!Latch || !Init || P->getNumIncomingValues() != 2 ||
        P->getParent()->isEHPad())
      return false;
    auto *Update = dyn_cast<BinaryOperator>(P->getIncomingValueForBlock(Latch));
    if (!Update || (Step && Step != Update) || !is_contained(Expr.Ops, Update))
      return false;
    Step = Update;
    Seed = P->getIncomingValueForBlock(Init);
    Current = Current->getParentLoop();
    auto *Q = dyn_cast<PHINode>(Seed);
    if (Q && Current && Q->getParent() == Current->getHeader()) {
      if (j != 0)
        return false;
      Phis.push_back(Q);
    }
  }
  if (!isa<UncondBrInst>(Init->getTerminator()) || Init->isEHPad() ||
      !L.contains(Step) || is_contained(Phis, Seed) ||
      llvm::find(Expr.Ops, Step) - Expr.Ops.begin() > 7)
    return false;

  // Keep the prediction independent of the actual recurrence. Only the
  // non-faulting prefetch observes its values; no load or check is moved.
  IRBuilder<> B(Init->getTerminator());
  Value *Ahead = B.CreateFreeze(Seed);
  for (unsigned i = 0; i < 12; ++i)
    Ahead = Expr.evaluate(B, Ahead, Step);
  SmallDenseMap<Value *, Value *, 4> M;
  M[Seed] = Ahead;
  for (auto *P : Phis)
    M[P] = PHINode::Create(P->getType(), 2, "ahead", P->getIterator());
  B.SetInsertPoint(Step);
  M[Step] = Expr.evaluate(B, M[Expr.State], Step);
  for (auto *P : Phis)
    for (unsigned i = 0; i < 2; ++i)
      cast<PHINode>(M[P])->addIncoming(M[P->getIncomingValue(i)],
                                       P->getIncomingBlock(i));

  B.SetInsertPoint(&G);
  Value *Next = Expr.evaluate(B, M[Expr.State], Index);
  auto *Addr = B.CreateGEP(G.getSourceElementType(), Base, Next);
  B.CreateIntrinsic(Intrinsic::prefetch, {Addr->getType()},
                    {Addr, B.getInt32(0), B.getInt32(3), B.getInt32(1)});
  return true;
}

struct PrefetchIndices : OptionalPassInfoMixin<PrefetchIndices> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &AM) {
    const auto &DL = F.getDataLayout();
    if (F.hasOptNone() || F.hasOptSize() ||
        F.hasFnAttribute(Attribute::NoMerge) ||
        F.hasFnAttribute(Attribute::Naked) ||
        F.hasFnAttribute(Attribute::NoDuplicate) || F.isPresplitCoroutine() ||
        F.hasGC() ||
        F.getParent()->getTargetTriple().getArch() != Triple::x86_64 ||
        DL.getIndexSizeInBits(0) != 64 || DL.getPointerSizeInBits(0) != 64 ||
        DL.isNonIntegralAddressSpace(0) || DL.hasUnstableRepresentation(0U) ||
        DL.hasExternalState(0U))
      return PreservedAnalyses::all();
    for (Attribute A : F.getAttributes().getFnAttrs())
      if (A.isEnumAttribute() &&
          Attribute::getNameFromAttrKind(A.getKindAsEnum())
              .starts_with("sanitize_"))
        return PreservedAnalyses::all();
    auto &LI = AM.getResult<LoopAnalysis>(F);
    auto &DT = AM.getResult<DominatorTreeAnalysis>(F);
    for (auto &BB : F) {
      auto *L = LI.getLoopFor(&BB);
      if (!L || BB.isEHPad() || BB.hasAddressTaken())
        continue;
      for (auto &I : BB)
        if (auto *G = dyn_cast<GetElementPtrInst>(&I);
            G && prefetchIndex(*G, *L, DT))
          return PreservedAnalyses::none();
    }
    return PreservedAnalyses::all();
  }
};
} // namespace
