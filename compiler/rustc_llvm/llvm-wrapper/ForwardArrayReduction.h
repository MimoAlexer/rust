// Fold a private evolving bound proven never to change, then forward a
// simple array reduction from the values stored during construction.
#pragma once

#include "llvm/Analysis/AliasAnalysis.h"
#include "llvm/Analysis/CaptureTracking.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/PatternMatch.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Transforms/InstCombine/InstCombine.h"
#include "llvm/Transforms/Scalar/SROA.h"
#include "llvm/Transforms/Scalar/SimplifyCFG.h"

namespace {
namespace array_reductions {
using namespace llvm;

// Check all uses of a private entry-block alloca. Outside the equality arm,
// only the preheader can write its first field. Plain loads and writes to
// disjoint fields cannot leak this alloca's address.
ConstantInt *initialValue(Loop &L, BasicBlock *Guard, LoadInst *Load) {
  auto *Slot = dyn_cast<AllocaInst>(Load->getPointerOperand());
  auto *Pre = L.getLoopPreheader();
  if (!Slot || !Pre || !Slot->isStaticAlloca() || Slot->getAddressSpace() ||
      Slot->isUsedWithInAlloca() || Slot->isSwiftError() ||
      PointerMayBeCaptured(Slot, true) || !Load->isSimple() ||
      !Load->getType()->isIntegerTy())
    return nullptr;
  const auto &DL = Load->getDataLayout();
  uint64_t Width = DL.getTypeStoreSize(Load->getType()).getFixedValue();
  ConstantInt *Init = nullptr;
  for (User *U : Slot->users()) {
    if (auto *S = dyn_cast<StoreInst>(U)) {
      if (Init || S->getParent() != Pre || S->getPointerOperand() != Slot ||
          !S->isSimple() ||
          S->getValueOperand()->getType() != Load->getType() ||
          !(Init = dyn_cast<ConstantInt>(S->getValueOperand())))
        return nullptr;
    } else if (auto *Life = dyn_cast<LifetimeIntrinsic>(U)) {
      if (Life->getParent() == Pre || L.contains(Life))
        return nullptr;
    } else if (auto *Call = dyn_cast<CallBase>(U)) {
      if (Call->getParent() != Guard || Call->isInlineAsm())
        return nullptr;
    } else if (auto *G = dyn_cast<GetElementPtrInst>(U)) {
      if (!G->isInBounds() || G->getNumIndices() != 1 ||
          !G->getSourceElementType()->isIntegerTy(8))
        return nullptr;
      auto *Offset = dyn_cast<ConstantInt>(G->getOperand(1));
      if (!Offset || Offset->getBitWidth() != DL.getIndexSizeInBits(0) ||
          Offset->isNegative() || Offset->getValue().ult(Width))
        return nullptr;
      for (User *V : G->users()) {
        auto *S = dyn_cast<StoreInst>(V);
        if (auto *Read = dyn_cast<LoadInst>(V)) {
          if (!Read->isSimple())
            return nullptr;
        } else if (!S || !S->isSimple() || S->getPointerOperand() != G ||
                   S->getValueOperand() == G)
          return nullptr;
      }
    } else if (!isa<LoadInst>(U) || !cast<LoadInst>(U)->isSimple())
      return nullptr;
  }
  return Init;
}

bool countsFromZero(PHINode *Index, Loop &L, Value *Next) {
  auto *Increment = dyn_cast<BinaryOperator>(Next);
  return Index && Index->getParent() == L.getHeader() &&
         Index->getNumIncomingValues() == 2 &&
         Index->getType()->isIntegerTy(64) &&
         PatternMatch::match(
             Index->getIncomingValueForBlock(L.getLoopPreheader()),
             PatternMatch::m_Zero()) &&
         Index->getIncomingValueForBlock(L.getLoopLatch()) == Next &&
         Increment && Increment->getOpcode() == Instruction::Add &&
         Increment->getOperand(0) == Index &&
         PatternMatch::match(Increment->getOperand(1), PatternMatch::m_One());
}

// On any iteration reaching the unique latch, both a zero-based induction and
// the vector length have advanced by exactly one. The final increment equals N.
ConstantInt *tripLimit(Loop &L) {
  auto *H = L.getHeader(), *Latch = L.getLoopLatch();
  if (!Latch || Latch == H || !L.getLoopPreheader() ||
      L.getNumBackEdges() != 1 || !L.isInnermost())
    return nullptr;
  auto *Br = dyn_cast<CondBrInst>(Latch->getTerminator());
  if (!Br || Br->getSuccessor(1) != H || L.contains(Br->getSuccessor(0)))
    return nullptr;
  for (BasicBlock *BB : L.blocks()) {
    if (BB->hasAddressTaken() || BB->isEHPad() ||
        !isa<UncondBrInst, CondBrInst, InvokeInst>(BB->getTerminator()))
      return nullptr;
    for (Instruction &I : *BB)
      if (auto *Call = dyn_cast<CallBase>(&I))
        if (Call->hasFnAttr(Attribute::ReturnsTwice) ||
            Call->getIntrinsicID() == Intrinsic::eh_sjlj_setjmp ||
            Call->isInlineAsm() || Call->isConvergent())
          return nullptr;
  }
  auto *Cmp = dyn_cast<ICmpInst>(Br->getCondition());
  if (!Cmp || Cmp->getPredicate() != ICmpInst::ICMP_EQ)
    return nullptr;
  auto *N = dyn_cast<ConstantInt>(Cmp->getOperand(1));
  auto *Next = dyn_cast<BinaryOperator>(Cmp->getOperand(0));
  if (!N || !Next || N->isZero() || N->isNegative() ||
      !countsFromZero(dyn_cast<PHINode>(Next->getOperand(0)), L, Next))
    return nullptr;
  return N;
}

// Induction: before the first equality the limit still has its initial
// value. A counter strictly below that limit can never reach the writer.
bool foldGuard(Loop &L, LoopInfo &LI) {
  auto *H = L.getHeader();
  auto *Br = dyn_cast<CondBrInst>(H->getTerminator());
  if (!Br)
    return false;
  auto *Cmp = dyn_cast<ICmpInst>(Br->getCondition());
  if (!Cmp || !Cmp->isEquality() || !Cmp->hasOneUse() || Cmp->getParent() != H)
    return false;
  if (!isa<LoadInst>(Cmp->getOperand(0)) && !isa<LoadInst>(Cmp->getOperand(1)))
    return false;
  auto *N = tripLimit(L);
  if (!N)
    return false;
  // Avoid running canonicalization unless a candidate scan follows.
  auto *After = L.getLoopLatch()->getTerminator()->getSuccessor(0);
  auto *Skip = dyn_cast<CondBrInst>(After->getTerminator());
  if (!Skip)
    return false;
  auto *Scan = LI.getLoopFor(Skip->getSuccessor(1));
  if (!Scan || Scan->getNumBlocks() != 1 || Scan->getLoopPredecessor() != After)
    return false;
  bool Equal = Cmp->getPredicate() == ICmpInst::ICMP_EQ;
  auto *Guard = Br->getSuccessor(Equal ? 0 : 1);
  if (Guard == H || Guard->getSinglePredecessor() != H ||
      Guard->hasAddressTaken())
    return false;
  for (unsigned I : {0, 1}) {
    auto *Load = dyn_cast<LoadInst>(Cmp->getOperand(I));
    if (!Load || Load->getParent() != H)
      continue;
    auto *Index = dyn_cast<PHINode>(Cmp->getOperand(!I));
    if (!Index || Index->getParent() != H ||
        !countsFromZero(Index, L,
                        Index->getIncomingValueForBlock(L.getLoopLatch())))
      continue;
    auto *Init = initialValue(L, Guard, Load);
    if (!Init || Init->getValue().ult(N->getValue()))
      continue;
    Br->setCondition(ConstantInt::get(Br->getCondition()->getType(), !Equal));
    return true;
  }
  return false;
}

bool storesWithinRecord(GetElementPtrInst *Item, StoreInst *Field,
                        uint64_t Stride, const DataLayout &DL) {
  auto Width = DL.getTypeStoreSize(Field->getValueOperand()->getType());
  if (Width.isScalable() || Width.getFixedValue() > Stride)
    return false;
  for (User *U : Item->users()) {
    if (U == Field)
      continue;
    auto *G = dyn_cast<GetElementPtrInst>(U);
    if (!G || G->getPointerOperand() != Item || !G->isInBounds() ||
        G->getNumIndices() != 1 || !G->getSourceElementType()->isIntegerTy(8))
      return false;
    auto *Offset = dyn_cast<ConstantInt>(G->getOperand(1));
    if (!Offset || Offset->getBitWidth() != 64 ||
        Offset->getValue().ult(Width.getFixedValue()) ||
        Offset->getValue().uge(Stride))
      return false;
    for (User *V : G->users()) {
      auto *S = dyn_cast<StoreInst>(V);
      if (!S || !S->isSimple() || S->getPointerOperand() != G ||
          S->getValueOperand() == G || S->getParent() != Field->getParent())
        return false;
      auto Size = DL.getTypeStoreSize(S->getValueOperand()->getType());
      if (Size.isScalable() ||
          Size.getFixedValue() > Stride - Offset->getZExtValue())
        return false;
    }
  }
  return true;
}

bool fuse(Loop &L, LoopInfo &LI, AAResults &AA, DominatorTree &DT) {
  BasicBlock *H = L.getHeader(), *Pre = L.getLoopPreheader(),
             *Latch = L.getLoopLatch();
  auto *N = tripLimit(L);
  if (!N)
    return false;
  auto *After = Latch->getTerminator()->getSuccessor(0);
  if (After->getSinglePredecessor() != Latch || After->hasAddressTaken())
    return false;
  auto *EmptyBr = dyn_cast<CondBrInst>(After->getTerminator());
  if (!EmptyBr)
    return false;
  auto *Empty = dyn_cast<ICmpInst>(EmptyBr->getCondition());
  if (!Empty || Empty->getPredicate() != ICmpInst::ICMP_EQ ||
      !PatternMatch::match(Empty->getOperand(1), PatternMatch::m_Zero()))
    return false;
  auto *Len = dyn_cast<BinaryOperator>(Empty->getOperand(0));
  if (!Len || !countsFromZero(dyn_cast<PHINode>(Len->getOperand(0)), L, Len))
    return false;
  // The reader must scan exactly this many records, from the same
  // allocation, with a matching constant byte stride and no side effects.
  auto *IV = Len->getOperand(0);
  auto *Body = EmptyBr->getSuccessor(1), *Join = EmptyBr->getSuccessor(0);
  auto *Scan = LI.getLoopFor(Body);
  if (!Scan || Scan->getNumBlocks() != 1 || Scan->getHeader() != Body ||
      Scan->getLoopPredecessor() != After || Scan->getLoopLatch() != Body ||
      Body->size() != 8 || Body->hasAddressTaken())
    return false;
  auto *DoneBr = dyn_cast<CondBrInst>(Body->getTerminator());
  if (!DoneBr || DoneBr->getSuccessor(0) != Join ||
      DoneBr->getSuccessor(1) != Body)
    return false;
  auto *Done = dyn_cast<ICmpInst>(DoneBr->getCondition());
  if (!Done || Done->getParent() != Body ||
      Done->getPredicate() != ICmpInst::ICMP_EQ || !Done->hasOneUse())
    return false;
  auto *Cursor = dyn_cast<GetElementPtrInst>(Done->getOperand(0));
  auto *End = dyn_cast<GetElementPtrInst>(Done->getOperand(1));
  if (!Cursor || Cursor->getParent() != Body || !Cursor->hasNUses(2) || !End ||
      End->getParent() != After || !End->hasOneUse() || !Cursor->isInBounds() ||
      !End->isInBounds() || !Cursor->getSourceElementType()->isIntegerTy(8) ||
      !End->getSourceElementType()->isIntegerTy(8) ||
      Cursor->getNumIndices() != 1 || End->getNumIndices() != 1)
    return false;
  auto *Step = dyn_cast<ConstantInt>(Cursor->getOperand(1));
  auto *Bytes = dyn_cast<BinaryOperator>(End->getOperand(1));
  if (!Step || Step->isNegative() || Step->isZero() ||
      Step->getBitWidth() != 64 || !Bytes || Bytes->getOperand(0) != Len ||
      (Bytes->getOpcode() != Instruction::Mul &&
       Bytes->getOpcode() != Instruction::Shl) ||
      !Bytes->hasNoUnsignedWrap())
    return false;
  uint64_t Stride = Step->getZExtValue();
  if (N->getZExtValue() > INT64_MAX / Stride)
    return false;
  auto *Factor = dyn_cast<ConstantInt>(Bytes->getOperand(1));
  if (!Factor || !((Bytes->getOpcode() == Instruction::Mul && Factor == Step) ||
                   (Bytes->getOpcode() == Instruction::Shl &&
                    Factor->getZExtValue() < 63 &&
                    (uint64_t(1) << Factor->getZExtValue()) == Stride)))
    return false;
  // Require a private allocation whose provenance has not escaped before the
  // scan.
  auto *Base = dyn_cast<CallBase>(End->getPointerOperand());
  auto *P = dyn_cast<PHINode>(Cursor->getPointerOperand());
  if (!Base || !Base->getType()->isPointerTy() ||
      !Base->hasRetAttr(Attribute::NoAlias) ||
      !Base->hasRetAttr(Attribute::NoUndef) ||
      Base->getType()->getPointerAddressSpace() || !L.isLoopInvariant(Base) ||
      !P || P->getParent() != Body || P->getNumIncomingValues() != 2 ||
      !P->hasNUses(2) || P->getIncomingValueForBlock(After) != Base ||
      P->getIncomingValueForBlock(Body) != Cursor)
    return false;
  if (capturesAnything(PointerMayBeCapturedBefore(
          Base, true, After->getTerminator(), &DT, false,
          CaptureComponents::Provenance, capturesAnything, &LI, 128)))
    return false;
  auto *Red = dyn_cast<PHINode>(&Body->front() == P ? P->getNextNode()
                                                    : &Body->front());
  if (!Red || !Red->hasOneUse() || Red->getNumIncomingValues() != 2 ||
      !Red->getType()->isIntegerTy())
    return false;
  auto *Initial = dyn_cast<ConstantInt>(Red->getIncomingValueForBlock(After));
  auto *Sum = dyn_cast<BinaryOperator>(Red->getIncomingValueForBlock(Body));
  if (!Sum || !Initial || Sum->getParent() != Body ||
      Sum->getOpcode() != Instruction::Add || Sum->hasPoisonGeneratingFlags() ||
      !Sum->hasNUses(2) || Sum->getOperand(0) != Red)
    return false;
  auto *Wide = dyn_cast<CastInst>(Sum->getOperand(1));
  if (!Wide || !isa<SExtInst, ZExtInst>(Wide) || Wide->getParent() != Body ||
      !Wide->hasOneUse())
    return false;
  auto *Read = dyn_cast<LoadInst>(Wide->getOperand(0));
  if (!Read || !Read->isSimple() || Read->getParent() != Body ||
      !Read->hasOneUse() || Read->getPointerOperand() != P ||
      !Read->getType()->isIntegerTy() ||
      Read->getType()->getIntegerBitWidth() % 8 != 0)
    return false;
  auto *Out = dyn_cast<PHINode>(&Join->front());
  if (!Out || Out->getNumIncomingValues() != 2 ||
      Out->getIncomingValueForBlock(Body) != Sum ||
      Out->getIncomingValueForBlock(After) != Initial)
    return false;
  if (After->size() != 4 || Bytes->getParent() != After ||
      Empty->getParent() != After)
    return false;
  const auto &DL = H->getParent()->getDataLayout();
  for (auto &I : *H) {
    auto *S = dyn_cast<StoreInst>(&I);
    if (!S || !S->isSimple() ||
        S->getValueOperand()->getType() != Read->getType())
      continue;
    auto *Item = dyn_cast<GetElementPtrInst>(S->getPointerOperand());
    if (!Item || Item->getParent() != H || !Item->isInBounds() ||
        Item->getPointerOperand() != Base || Item->getNumIndices() != 1 ||
        Item->getOperand(1) != IV ||
        DL.getTypeAllocSize(Item->getSourceElementType()).isScalable() ||
        DL.getTypeAllocSize(Item->getSourceElementType()) != Stride ||
        !storesWithinRecord(Item, S, Stride, DL))
      continue;
    // Reject writes through any other pointer, including calls, across all
    // iterations.
    BatchAAResults BAA(AA);
    BAA.enableCrossIterationMode();
    auto Loc = MemoryLocation::getAfter(Base);
    for (auto *BB : L.blocks())
      for (auto &J : *BB) {
        if (&J == S)
          continue;
        if (auto *Other = dyn_cast<StoreInst>(&J)) {
          auto *G = dyn_cast<GetElementPtrInst>(Other->getPointerOperand());
          if (G && G->getPointerOperand() == Item)
            continue;
        }
        if (isModSet(BAA.getModRefInfo(&J, Loc)))
          return false;
      }
    // Add each exact stored value to a new producer phi. A frozen operand
    // ensures an undef cannot pick different bits for the store and sum.
    auto *Running = PHINode::Create(Sum->getType(), 2, "running", H->begin());
    Running->addIncoming(Initial, Pre);
    IRBuilder<> B(S);
    auto *Val = B.CreateFreeze(S->getValueOperand());
    S->setOperand(0, Val);
    auto *Incr = B.CreateAdd(
        Running, B.CreateCast(Wide->getOpcode(), Val, Sum->getType()));
    Running->addIncoming(Incr, Latch);
    // The scan's only observable value is the wrapping sum. Retain the
    // original incoming edge and let ordinary DCE discard the dead load.
    Out->setIncomingValueForBlock(Body, Incr);
    DoneBr->setCondition(B.getTrue());
    return true;
  }
  return false;
}

struct ForwardArrayReduction : OptionalPassInfoMixin<ForwardArrayReduction> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &AM) {
    auto &LI = AM.getResult<LoopAnalysis>(F);
    const auto &DL = F.getDataLayout();
    if (F.hasOptNone() || F.hasOptSize() || F.isPresplitCoroutine() ||
        F.hasGC() || F.hasFnAttribute(Attribute::StrictFP) ||
        F.hasFnAttribute(Attribute::Naked) ||
        F.hasFnAttribute(Attribute::SanitizeAddress) ||
        F.hasFnAttribute(Attribute::SanitizeThread) ||
        F.hasFnAttribute(Attribute::SanitizeMemory) ||
        F.hasFnAttribute(Attribute::SanitizeHWAddress) ||
        F.hasFnAttribute(Attribute::SanitizeMemTag) ||
        F.hasFnAttribute(Attribute::SanitizeType) || LI.empty() ||
        DL.getIndexSizeInBits(0) != 64 || DL.getPointerSizeInBits(0) != 64 ||
        DL.isNonIntegralAddressSpace(0) || DL.hasUnstableRepresentation(0U) ||
        DL.hasExternalState(0U))
      return PreservedAnalyses::all();

    bool Changed = false;
    for (Loop *L : LI)
      if (foldGuard(*L, LI)) {
        Changed = true;
        break;
      }
    if (!Changed)
      return PreservedAnalyses::all();
    // Promote the private slot after removing its conditional writer.
    // Avoid extra cleanups unless a guard really changed.
    AM.invalidate(F, PreservedAnalyses::none());
    FunctionPassManager Cleanup;
    Cleanup.addPass(SimplifyCFGPass());
    Cleanup.addPass(SROAPass(SROAOptions::PreserveCFG));
    Cleanup.addPass(InstCombinePass());
    Cleanup.addPass(SimplifyCFGPass());
    Cleanup.run(F, AM);
    auto &Loops = AM.getResult<LoopAnalysis>(F);
    auto &AA = AM.getResult<AAManager>(F);
    auto &DT = AM.getResult<DominatorTreeAnalysis>(F);
    for (Loop *L : Loops)
      if (fuse(*L, Loops, AA, DT))
        break;
    return PreservedAnalyses::none();
  }
};
} // namespace array_reductions
} // namespace
