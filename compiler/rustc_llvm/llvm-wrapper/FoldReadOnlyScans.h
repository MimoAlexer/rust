#pragma once

#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/MemorySSA.h"
#include "llvm/Analysis/ScalarEvolution.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/PatternMatch.h"
#include "llvm/Passes/PassBuilder.h"
namespace {
using namespace llvm;

bool readOnlyScan(Loop &L) {
  const DataLayout &DL = L.getHeader()->getDataLayout();
  if (DL.isNonIntegralAddressSpace(0) || DL.hasUnstableRepresentation(0U) ||
      DL.hasExternalState(0U))
    return false;
  for (BasicBlock *BB : L.blocks()) {
    if (BB->hasAddressTaken() || BB->isEHPad())
      return false;
    for (Instruction &I : *BB) {
      if (auto *Load = dyn_cast<LoadInst>(&I)) {
        if (!Load->isSimple() || Load->getPointerAddressSpace() != 0 ||
            (!Load->getType()->isIntegerTy() &&
             !Load->getType()->isPointerTy()))
          return false;
      } else if (auto *A = dyn_cast<AssumeInst>(&I)) {
        if (A->hasOperandBundles())
          return false;
      } else if (isa<BinaryOperator, ZExtInst, SExtInst, TruncInst>(I)) {
        if (!I.getType()->isIntegerTy())
          return false;
      } else if (!isa<PHINode, GetElementPtrInst, ICmpInst, SelectInst,
                      CondBrInst, UncondBrInst, SwitchInst>(I))
        return false;
    }
  }
  return true;
}

// The only state flowing between scans is a trip counter and a wrapping
// sum. Neither influences which elements we visit, including early exits.
bool foldScan(Loop &L, ScalarEvolution &SE) {
  if (L.getSubLoops().size() != 1)
    return false;
  Loop &Inner = *L.getSubLoops().front();
  auto *H = L.getHeader(), *Latch = L.getLoopLatch();
  auto *Pre = L.getLoopPreheader(), *IL = Inner.getLoopLatch();
  if (!Latch || !IL || !Pre || !Inner.isInnermost() ||
      Inner.getLoopPreheader() != H ||
      L.getNumBlocks() != Inner.getNumBlocks() + 2 ||
      Latch->getSinglePredecessor() != IL ||
      !isa<UncondBrInst>(H->getTerminator()) ||
      std::distance(H->phis().begin(), H->phis().end()) != 2)
    return false;
  auto *Br = dyn_cast<CondBrInst>(Latch->getTerminator());
  if (!Br)
    return false;
  auto *Cmp = dyn_cast<ICmpInst>(Br->getCondition());
  if (!Cmp || !Cmp->isEquality() || !Cmp->hasOneUse() ||
      Cmp->getParent() != Latch ||
      Br->getSuccessor(Cmp->getPredicate() == ICmpInst::ICMP_EQ) != H)
    return false;
  auto *Inc = dyn_cast<BinaryOperator>(Cmp->getOperand(0));
  auto *Count = dyn_cast<ConstantInt>(Cmp->getOperand(1));
  if (!Inc || !Count || Count->getLimitedValue() < 2 ||
      Inc->getOpcode() != Instruction::Add || !Inc->hasNoUnsignedWrap() ||
      !Inc->hasNUses(2) ||
      !PatternMatch::match(Inc->getOperand(1), PatternMatch::m_One()))
    return false;
  auto *Counter = dyn_cast<PHINode>(Inc->getOperand(0));
  if (!Counter || Counter->getParent() != H || !Counter->hasOneUse() ||
      Counter->getIncomingValueForBlock(Latch) != Inc ||
      !PatternMatch::match(Counter->getIncomingValueForBlock(Pre),
                           PatternMatch::m_Zero()))
    return false;

  auto *Sum = cast<PHINode>(&H->front());
  if (Sum == Counter)
    Sum = cast<PHINode>(Sum->getNextNode());
  if (!Sum->getType()->isIntegerTy() || !Sum->hasOneUse() ||
      !PatternMatch::match(Sum->getIncomingValueForBlock(Pre),
                           PatternMatch::m_Zero()))
    return false;
  auto *Part = dyn_cast<PHINode>(*Sum->user_begin());
  auto *Last = dyn_cast<Instruction>(Sum->getIncomingValueForBlock(Latch));
  if (!Part || Part->getParent() != Inner.getHeader() || !Part->hasOneUse() ||
      Part->getIncomingValueForBlock(H) != Sum || !Last ||
      Last->getParent() != Latch || !Last->hasNUses(2))
    return false;

  // A wrapping addition of the same subtotal after each complete scan is
  // part of the repeated sum. Neither its value nor the inner sum may feed
  // any other operation, including the early-exit tests.
  auto *End = dyn_cast<PHINode>(Last);
  if (!End) {
    auto *Bias = dyn_cast<BinaryOperator>(Last);
    if (!Bias || Bias->getOpcode() != Instruction::Add ||
        Bias->hasPoisonGeneratingFlags())
      return false;
    unsigned Invariant = L.isLoopInvariant(Bias->getOperand(1)) ? 1 : 0;
    End = dyn_cast<PHINode>(Bias->getOperand(1 - Invariant));
    if (!L.isLoopInvariant(Bias->getOperand(Invariant)) || !End ||
        End->getParent() != Latch || !End->hasOneUse())
      return false;
  }
  auto *Add = dyn_cast<BinaryOperator>(Part->getIncomingValueForBlock(IL));
  if (!Add || Add->getOpcode() != Instruction::Add || Add->hasNoSignedWrap() ||
      Add->hasNoUnsignedWrap() || !Add->hasNUses(2) || Add->getParent() != IL ||
      *Part->user_begin() != Add || End->getIncomingValueForBlock(IL) != Add)
    return false;

  auto *Exit = Br->getSuccessor(Cmp->getPredicate() != ICmpInst::ICMP_EQ);
  PHINode *Result = nullptr;
  for (User *U : Last->users())
    if (U != Sum)
      Result = dyn_cast<PHINode>(U);
  if (!Result || Result->getParent() != Exit || L.contains(Exit) ||
      Result->getIncomingValueForBlock(Latch) != Last || !readOnlyScan(L))
    return false;

  // Keep the first scan intact, with its panic paths, and scale only the
  // normal exit value. Multiplication is modulo the accumulator's width.
  SE.forgetTopmostLoop(&L);
  SE.forgetValue(Result);
  IRBuilder<> B(Br);
  auto *Factor = ConstantInt::get(
      Last->getType(),
      Count->getValue().zextOrTrunc(Last->getType()->getIntegerBitWidth()));
  auto *All = B.CreateMul(Last, Factor, "repeated.sum");
  Result->setIncomingValueForBlock(Latch, All);
  Cmp->setOperand(1, ConstantInt::get(Count->getType(), 1));
  return true;
}

struct FoldReadOnlyScans : OptionalPassInfoMixin<FoldReadOnlyScans> {
  PreservedAnalyses run(Loop &L, LoopAnalysisManager &,
                        LoopStandardAnalysisResults &AR, LPMUpdater &) {
    Function *F = L.getHeader()->getParent();
    if (F->hasOptNone() || F->hasOptSize() ||
        F->hasFnAttribute(Attribute::StrictFP) ||
        F->hasFnAttribute(Attribute::SanitizeAddress) ||
        F->hasFnAttribute(Attribute::SanitizeThread) ||
        F->hasFnAttribute(Attribute::SanitizeMemory) ||
        F->hasFnAttribute(Attribute::SanitizeHWAddress) ||
        F->hasFnAttribute(Attribute::SanitizeMemTag) ||
        F->hasFnAttribute(Attribute::SanitizeType) || !foldScan(L, AR.SE))
      return PreservedAnalyses::all();
    auto PA = getLoopPassPreservedAnalyses();
    PA.preserve<MemorySSAAnalysis>();
    return PA;
  }
};
} // namespace
