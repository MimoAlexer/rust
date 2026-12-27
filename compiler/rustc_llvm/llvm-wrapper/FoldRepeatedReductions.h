#pragma once

#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/MemorySSA.h"
#include "llvm/Analysis/ScalarEvolution.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Transforms/Scalar/LoopPassManager.h"

namespace {
namespace fold_reductions {
using namespace llvm;

// Sum op(X,i) over i in [0,N) with fixed-width, wrapping arithmetic.
Value *foldTerms(BinaryOperator &Op, PHINode *IV, ConstantInt *Count) {
  if (Op.hasPoisonGeneratingFlags())
    return nullptr;
  bool Left = Op.getOperand(0) == IV;
  if (!Left && Op.getOperand(1) != IV)
    return nullptr;
  Value *X = Op.getOperand(Left ? 1 : 0);
  IRBuilder<> B(&Op);
  const APInt &N = Count->getValue();
  APInt M = N - 1;
  APInt Tri = N[0] ? N * M.lshr(1) : N.lshr(1) * M;
  if (Op.getOpcode() == Instruction::Mul)
    return B.CreateMul(X, B.getInt(Tri));
  if (Op.getOpcode() == Instruction::Add)
    return B.CreateAdd(B.CreateMul(X, Count), B.getInt(Tri));
  if (Op.getOpcode() == Instruction::Sub) {
    auto *Scaled = B.CreateMul(X, Count);
    return Left ? B.CreateSub(B.getInt(Tri), Scaled)
                : B.CreateSub(Scaled, B.getInt(Tri));
  }
  // With N a power of two, each low bit of i is set exactly N/2 times.
  if (!N.isPowerOf2())
    return nullptr;
  if (Op.getOpcode() == Instruction::And)
    return B.CreateMul(B.CreateAnd(X, M), B.getInt(N.lshr(1)));
  if (Op.getOpcode() == Instruction::Xor)
    return B.CreateAdd(B.CreateMul(B.CreateAnd(X, ~M), Count), B.getInt(Tri));
  if (Op.getOpcode() == Instruction::Or) {
    // The closed form uses X twice, so keep both copies consistent for undef.
    X = B.CreateFreeze(X);
    return B.CreateMul(B.CreateAdd(X, B.CreateOr(X, M)), B.getInt(N.lshr(1)));
  }
  return nullptr;
}

// Require two outer phis (counter and accumulator), an otherwise empty
// outer loop and one single-block, side-effect-free inner scan.
// Neither the address sequence nor its exit may depend on the pass number
// or the accumulator. The only value allowed to escape is the final sum.
bool foldScan(Loop &L) {
  if (L.getNumBlocks() != 3 || L.getSubLoops().size() != 1)
    return false;
  Loop *Inner = L.getSubLoops().front();
  BasicBlock *H = L.getHeader(), *T = L.getLoopLatch(),
             *Body = Inner->getHeader();
  if (!T || L.getExitingBlock() != T || !L.getLoopPreheader() ||
      H->size() != 3 || T->size() != 4 || Inner->getNumBlocks() != 1 ||
      Inner->getLoopPreheader() != H || Inner->getLoopLatch() != Body ||
      Inner->getExitBlock() != T || !isa<UncondBrInst>(H->getTerminator()) ||
      !isa<CondBrInst>(Body->getTerminator()))
    return false;
  auto *IV = L.getCanonicalInductionVariable();
  auto *Br = dyn_cast<CondBrInst>(T->getTerminator());
  if (!IV || !IV->hasNUses(2) || !Br || !IV->getType()->isIntegerTy())
    return false;
  auto *Cmp = dyn_cast<ICmpInst>(Br->getCondition());
  auto *Inc = dyn_cast<BinaryOperator>(IV->getIncomingValueForBlock(T));
  if (!Cmp || !Cmp->hasOneUse() || !Cmp->isEquality() ||
      Cmp->getParent() != T || !Inc || Inc->getParent() != T ||
      !Inc->hasNUses(2) || Cmp->getOperand(0) != Inc ||
      Br->getSuccessor(Cmp->getPredicate() == ICmpInst::ICMP_EQ) != H)
    return false;
  auto *N = dyn_cast<ConstantInt>(Cmp->getOperand(1));
  if (!N || N->isNegative() || N->getValue().ult(2))
    return false;

  auto *Carry = dyn_cast<PHINode>(&T->front());
  if (!Carry || Carry->getNumIncomingValues() != 1)
    return false;
  auto *Acc =
      dyn_cast<PHINode>(&H->front() == IV ? IV->getNextNode() : &H->front());
  if (!Acc || !Acc->hasOneUse() || Acc->getIncomingValueForBlock(T) != Carry)
    return false;
  auto *Partial = dyn_cast<PHINode>(*Acc->user_begin());
  if (!Partial || Partial->getParent() != Body || !Partial->hasOneUse() ||
      Partial->getIncomingValueForBlock(H) != Acc)
    return false;
  auto *Sum = dyn_cast<BinaryOperator>(Carry->getIncomingValue(0));
  if (!Sum || Sum->getOpcode() != Instruction::Add ||
      Sum->getParent() != Body || Sum->hasPoisonGeneratingFlags() ||
      !Sum->hasNUses(2) || Partial->getIncomingValueForBlock(Body) != Sum ||
      *Partial->user_begin() != Sum)
    return false;
  unsigned TermIndex = Sum->getOperand(0) == Partial ? 1 : 0;
  auto *Term = dyn_cast<BinaryOperator>(Sum->getOperand(TermIndex));
  if (!Term || !Term->hasOneUse() || Term->getParent() != Body)
    return false;

  const DataLayout &DL = H->getParent()->getDataLayout();
  if (DL.isNonIntegralAddressSpace(0) || DL.hasUnstableRepresentation(0U) ||
      DL.hasExternalState(0U))
    return false;

  // Only ordinary integer reads, arithmetic and control flow are allowed. In
  // particular, reject checks that can panic, writes and atomic accesses.
  for (Instruction &I : *Body) {
    for (User *U : I.users())
      if (U != Carry &&
          (!isa<Instruction>(U) || cast<Instruction>(U)->getParent() != Body))
        return false;
    for (Value *V : I.operands())
      if (V->getType()->isPointerTy() &&
          V->getType()->getPointerAddressSpace() != 0)
        return false;
    if (auto *Load = dyn_cast<LoadInst>(&I)) {
      if (!Load->isSimple() || !Load->getType()->isIntegerTy())
        return false;
    } else if (!isa<CondBrInst>(I)) {
      Type *Ty = I.getType();
      if (!Ty->isIntegerTy() && !Ty->isPointerTy())
        return false;
      if (!isa<PHINode>(I) &&
          (!isa<BinaryOperator, ICmpInst, SExtInst, ZExtInst, TruncInst,
                GetElementPtrInst, SelectInst>(I) ||
           !isSafeToSpeculativelyExecute(&I)))
        return false;
    }
  }
  Value *Combined = foldTerms(*Term, IV, N);
  if (!Combined)
    return false;
  // Execute just one scan, leaving the inner loop and accumulator intact.
  Sum->setOperand(TermIndex, Combined);
  Cmp->setOperand(1, ConstantInt::get(IV->getType(), 1));
  return true;
}

struct FoldRepeatedReductions : OptionalPassInfoMixin<FoldRepeatedReductions> {
  PreservedAnalyses run(Loop &L, LoopAnalysisManager &AM,
                        LoopStandardAnalysisResults &AR, LPMUpdater &) {
    Function &F = *L.getHeader()->getParent();
    if (F.hasOptNone() || F.hasOptSize() ||
        F.hasFnAttribute(Attribute::StrictFP) ||
        F.hasFnAttribute(Attribute::SanitizeAddress) ||
        F.hasFnAttribute(Attribute::SanitizeThread) ||
        F.hasFnAttribute(Attribute::SanitizeMemory) ||
        F.hasFnAttribute(Attribute::SanitizeHWAddress) ||
        F.hasFnAttribute(Attribute::SanitizeMemTag) ||
        F.hasFnAttribute(Attribute::SanitizeType) || !foldScan(L))
      return PreservedAnalyses::all();
    AR.SE.forgetTopmostLoop(&L);
    auto PA = getLoopPassPreservedAnalyses();
    PA.preserve<MemorySSAAnalysis>();
    AM.invalidate(*L.getSubLoops().front(), PA);
    return PA;
  }
};
} // namespace fold_reductions
} // namespace
