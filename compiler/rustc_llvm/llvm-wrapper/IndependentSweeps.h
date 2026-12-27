// Keep a small range of independent records in cache across repeated sweeps.
// The accepted nest has no carried state other than its two induction
// variables. The inner loop may only read and write fields of its current
// record.
#pragma once

#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/PassManager.h"
#include "llvm/IR/PatternMatch.h"
#include "llvm/Passes/PassBuilder.h"

namespace {
using namespace llvm;

bool isField(Value *Address, Type *Ty, PHINode *Cursor, uint64_t Stride,
             const DataLayout &DL) {
  if (!Ty->isIntOrIntVectorTy() && !Ty->isFPOrFPVectorTy())
    return false;
  uint64_t Offset = 0;
  if (Address != Cursor) {
    auto *G = dyn_cast<GetElementPtrInst>(Address);
    if (!G || G->getPointerOperand() != Cursor || !G->isInBounds() ||
        !G->getSourceElementType()->isIntegerTy(8) || G->getNumIndices() != 1)
      return false;
    auto *C = dyn_cast<ConstantInt>(G->getOperand(1));
    if (!C || C->isNegative() || C->getBitWidth() != 64)
      return false;
    Offset = C->getZExtValue();
  }
  TypeSize Size = DL.getTypeStoreSize(Ty);
  return !Size.isScalable() && Offset < Stride &&
         Size.getFixedValue() <= Stride - Offset;
}

ICmpInst *exitTest(Loop &L) {
  auto *Latch = L.getLoopLatch();
  if (!Latch || L.getExitingBlock() != Latch)
    return nullptr;
  auto *Br = dyn_cast<CondBrInst>(Latch->getTerminator());
  if (!Br || Br->getSuccessor(1) != L.getHeader())
    return nullptr;
  auto *Cmp = dyn_cast<ICmpInst>(Br->getCondition());
  if (!Cmp || !Cmp->hasOneUse() || Cmp->getParent() != Latch ||
      Cmp->getPredicate() != ICmpInst::ICMP_EQ)
    return nullptr;
  return Cmp;
}

// ValueTracking does not always recognize a completed counting loop. A
// recurrence initialized by a constant and using wrapping add is also defined.
bool definedCount(Value *N) {
  if (isGuaranteedNotToBeUndefOrPoison(N))
    return true;
  auto *Add = dyn_cast<BinaryOperator>(N);
  if (!Add || Add->getOpcode() != Instruction::Add || Add->hasNoSignedWrap() ||
      Add->hasNoUnsignedWrap() || !isa<ConstantInt>(Add->getOperand(1)))
    return false;
  auto *Phi = dyn_cast<PHINode>(Add->getOperand(0));
  if (!Phi || Phi->getNumIncomingValues() != 2)
    return false;
  auto *A = Phi->getIncomingValue(0), *B = Phi->getIncomingValue(1);
  return (A == Add && isa<ConstantInt>(B)) || (B == Add && isa<ConstantInt>(A));
}

bool isByteCount(BinaryOperator *Bytes, ConstantInt *Step) {
  if (!Bytes ||
      (Bytes->getOpcode() != Instruction::Mul &&
       Bytes->getOpcode() != Instruction::Shl) ||
      !Bytes->hasNoUnsignedWrap() || !Bytes->getType()->isIntegerTy(64) ||
      !definedCount(Bytes->getOperand(0)))
    return false;
  if (Bytes->getOpcode() == Instruction::Mul)
    return Bytes->getOperand(1) == Step;
  // A power-of-two record size may turn the multiply into a shift.
  auto *Bits = dyn_cast<ConstantInt>(Bytes->getOperand(1));
  return Bytes->getOpcode() == Instruction::Shl && Bits &&
         Bits->getLimitedValue() < 63 &&
         (uint64_t(1) << Bits->getZExtValue()) == Step->getZExtValue();
}

// Block repeated, independent traversals of a contiguous array. Each
// (record, sweep) executes the original body in its original per-record order.
bool tileIndependentSweeps(Loop &Outer, const DataLayout &DL) {
  if (Outer.getSubLoops().size() != 1 || DL.getIndexSizeInBits(0) != 64 ||
      DL.getPointerSizeInBits(0) != 64 || DL.isNonIntegralAddressSpace(0) ||
      DL.hasUnstableRepresentation(0U) || DL.hasExternalState(0U))
    return false;
  Loop &Inner = *Outer.getSubLoops()[0];
  if (!Inner.isInnermost() || Outer.getNumBlocks() != Inner.getNumBlocks() + 2)
    return false;
  auto *OH = Outer.getHeader(), *IH = Inner.getHeader();
  auto *OL = Outer.getLoopLatch(), *IL = Inner.getLoopLatch();
  auto *Pre = Outer.getLoopPredecessor();
  auto *OC = exitTest(Outer), *IC = exitTest(Inner);
  if (!OC || !IC || !Pre || OH == OL || OH->size() != 2 || OL->size() != 3 ||
      !isa<UncondBrInst>(OH->getTerminator()) ||
      Inner.getLoopPreheader() != OH || Inner.getExitBlock() != OL)
    return false;
  for (BasicBlock *BB : Outer.blocks())
    if (BB->hasAddressTaken() || BB->isEHPad())
      return false;
  auto *K = dyn_cast<PHINode>(&OH->front()),
       *P = dyn_cast<PHINode>(&IH->front());
  if (!K || !P || K->getNumIncomingValues() != 2 ||
      P->getNumIncomingValues() != 2 || !K->getType()->isIntegerTy() ||
      !K->hasOneUse() || !P->getType()->isPointerTy() ||
      P->getType()->getPointerAddressSpace() != 0 ||
      isa<PHINode>(P->getNextNode()))
    return false;
  auto *Inc = dyn_cast<BinaryOperator>(OC->getOperand(0));
  auto *Trip = dyn_cast<ConstantInt>(OC->getOperand(1));
  if (!Inc || Inc->getOpcode() != Instruction::Add ||
      !Inc->hasNoUnsignedWrap() || !Inc->hasNUses(2) ||
      Inc->getOperand(0) != K || Inc->getParent() != OL ||
      !PatternMatch::match(Inc->getOperand(1), PatternMatch::m_One()) ||
      !Trip || Trip->getLimitedValue() < 2 ||
      K->getIncomingValueForBlock(OL) != Inc ||
      !PatternMatch::match(K->getIncomingValueForBlock(Pre),
                           PatternMatch::m_Zero()))
    return false;

  auto *Next = dyn_cast<GetElementPtrInst>(IC->getOperand(0));
  if (!Next || Next->getPointerOperand() != P || !Next->isInBounds() ||
      !Next->hasNoUnsignedWrap() || Next->getNumIndices() != 1 ||
      !Next->getSourceElementType()->isIntegerTy(8) || !Next->hasNUses(2) ||
      P->getIncomingValueForBlock(IL) != Next ||
      !Outer.isLoopInvariant(IC->getOperand(1)) ||
      !Outer.isLoopInvariant(P->getIncomingValueForBlock(OH)))
    return false;
  auto *Step = dyn_cast<ConstantInt>(Next->getOperand(1));
  if (!Step || Step->isNegative() || Step->isZero() ||
      Step->getBitWidth() != 64)
    return false;
  uint64_t Stride = Step->getZExtValue();
  // No early exits, irreducible cycles, external effects or escaping data.
  // Every memory access is within [cursor, cursor + stride).
  bool Writes = false;
  for (BasicBlock *BB : Inner.blocks()) {
    if (BB != IL)
      for (BasicBlock *Succ : successors(BB))
        if (Succ != IL && (BB != IH || Succ == IH))
          return false;
    for (Instruction &I : *BB) {
      for (User *U : I.users())
        if (!isa<Instruction>(U) || !Inner.contains(cast<Instruction>(U)))
          return false;
      if (auto *L = dyn_cast<LoadInst>(&I)) {
        if (!L->isSimple() ||
            !isField(L->getPointerOperand(), L->getType(), P, Stride, DL))
          return false;
      } else if (auto *S = dyn_cast<StoreInst>(&I)) {
        if (!S->isSimple() ||
            !isField(S->getPointerOperand(), S->getValueOperand()->getType(), P,
                     Stride, DL))
          return false;
        Writes = true;
      } else if (&I != P && !isa<BranchInst>(I) &&
                 (isa<CallBase, AllocaInst>(I) ||
                  !isSafeToSpeculativelyExecute(&I)))
        return false;
    }
  }
  if (!Writes)
    return false;

  // The range equals an integral number of records and is not empty.
  auto *Start = P->getIncomingValueForBlock(OH);
  auto *End = dyn_cast<GetElementPtrInst>(IC->getOperand(1));
  if (!isGuaranteedNotToBeUndefOrPoison(Start) || !End ||
      End->getPointerOperand() != Start || !End->isInBounds() ||
      !End->hasNoUnsignedWrap() || End->getNumIndices() != 1 ||
      !End->getSourceElementType()->isIntegerTy(8))
    return false;
  auto *Bytes = dyn_cast<BinaryOperator>(End->getOperand(1));
  if (!isByteCount(Bytes, Step))
    return false;
  auto *Guard = dyn_cast<CondBrInst>(Pre->getTerminator());
  if (!Guard || Guard->getSuccessor(1) != OH || Pre->hasAddressTaken())
    return false;
  auto *Empty = dyn_cast<ICmpInst>(Guard->getCondition());
  if (!Empty || Empty->getPredicate() != ICmpInst::ICMP_EQ ||
      Empty->getOperand(0) != Bytes->getOperand(0) ||
      !PatternMatch::match(Empty->getOperand(1), PatternMatch::m_Zero()))
    return false;

  // Make a tile loop around the original loop nest. Its inner walk
  // covers at most TileBytes bytes, and never goes beyond the original end.
  constexpr uint64_t CacheBytes = 8192;
  if (Stride > CacheBytes / 8)
    return false;
  const uint64_t TileBytes = (CacheBytes / Stride) * Stride;
  Function *F = OH->getParent();
  auto *Exit = Outer.getExitBlock();
  if (!Exit || Exit->hasAddressTaken() || Exit->isEHPad())
    return false;
  auto *TH = BasicBlock::Create(F->getContext(), "tile", F, OH);
  auto *TL = BasicBlock::Create(F->getContext(), "tile.done", F, Exit);
  IRBuilder<> B(TH);
  auto *Base = B.CreatePHI(Start->getType(), 2);
  auto *Left = B.CreatePHI(Bytes->getType(), 2);
  Base->addIncoming(Start, Pre);
  Left->addIncoming(Bytes, Pre);
  auto *Size = B.getInt64(TileBytes);
  auto *More = B.CreateICmpUGT(Left, Size);
  auto *Len = B.CreateSelect(More, Size, Left);
  auto *Limit = B.CreateInBoundsPtrAdd(Base, Len);
  Base->addIncoming(Limit, TL);
  Left->addIncoming(B.CreateSub(Left, Len), TL);
  B.CreateBr(OH);
  B.SetInsertPoint(TL);
  B.CreateCondBr(More, TH, Exit);
  Guard->replaceSuccessorWith(OH, TH);
  OH->replacePhiUsesWith(Pre, TH);
  OL->getTerminator()->replaceSuccessorWith(Exit, TL);
  Exit->replacePhiUsesWith(OL, TL);
  P->setIncomingValueForBlock(OH, Base);
  IC->setOperand(1, Limit);
  return true;
}

struct IndependentSweeps : OptionalPassInfoMixin<IndependentSweeps> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &AM) {
    if (F.hasOptNone() || F.hasOptSize() ||
        F.hasFnAttribute(Attribute::StrictFP) ||
        F.hasFnAttribute(Attribute::SanitizeAddress) ||
        F.hasFnAttribute(Attribute::SanitizeThread) ||
        F.hasFnAttribute(Attribute::SanitizeMemory) ||
        F.hasFnAttribute(Attribute::SanitizeHWAddress) ||
        F.hasFnAttribute(Attribute::SanitizeMemTag) ||
        F.hasFnAttribute(Attribute::SanitizeType))
      return PreservedAnalyses::all();
    for (Loop *L : AM.getResult<LoopAnalysis>(F))
      if (tileIndependentSweeps(*L, F.getDataLayout()))
        return PreservedAnalyses::none();
    return PreservedAnalyses::all();
  }
};
} // namespace
