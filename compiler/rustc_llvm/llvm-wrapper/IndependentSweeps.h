// Keep a small range of independent records in cache across repeated sweeps.
// The accepted nest has no carried state other than its two induction
// variables. The inner loop may only read and write fields of its current
// record.
#pragma once

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/StringExtras.h"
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

// Scalarize memory at the boundaries and hold field values in vectors while
// repeating a pure per-record update. Leave at least one original iteration
// for the scalar epilogue, so the existing exit and live-outs are untouched.
bool vectorSweep(Loop &Outer, Loop &Inner, PHINode *P, ICmpInst *IC,
                 Value *Start, Value *Count, ConstantInt *Trip,
                 uint64_t Stride) {
  auto *H = Inner.getHeader(), *L = Inner.getLoopLatch();
  Function *Parent = H->getParent();
  auto Features =
      Parent->hasFnAttribute("target-features")
          ? Parent->getFnAttribute("target-features").getValueAsString()
          : StringRef{};
  if (Parent->hasFnAttribute("use-soft-float") ||
      Parent->hasFnAttribute(Attribute::NoImplicitFloat) ||
      llvm::any_of(llvm::split(Features, ','), [](StringRef Feature) {
        return Feature == "-sse" || Feature == "-sse2" ||
               Feature == "+soft-float";
      }))
    return false;
  if (Trip->getLimitedValue() < 8 || Stride > 128 ||
      H->getModule()->getTargetTriple().getArch() != Triple::x86_64)
    return false;
  // Accept a straight-line body or a single if without an else. The latter
  // is predicated only after proving both arms write the same record fields.
  BasicBlock *Then = nullptr;
  FCmpInst *Condition = nullptr;
  if (H != L) {
    auto *Guard = dyn_cast<CondBrInst>(H->getTerminator());
    if (!Guard || Inner.getNumBlocks() != 3 || L->size() != 2 ||
        Guard->getSuccessor(1) != L)
      return false;
    Then = Guard->getSuccessor(0);
    Condition = dyn_cast<FCmpInst>(Guard->getCondition());
    if (!isa<UncondBrInst>(Then->getTerminator()) ||
        Then->getSingleSuccessor() != L || !Condition ||
        Condition->getParent() != H)
      return false;
  }
  // One initial, defined load per field. Requiring a common type and
  // naturally spaced offsets rules out partially overlapping accesses.
  struct Field {
    uint64_t Offset;
    bool Written = false;
    Value *State = nullptr;
    Value *Ptrs = nullptr;
    PHINode *Phi = nullptr;
  };
  SmallVector<Field, 8> Fields;
  DenseMap<Value *, unsigned> Access;
  Type *Ty = nullptr;
  auto RecordField = [&](Instruction &I, Value *Address, Type *T, bool IsLoad) {
    if (!Ty)
      Ty = T;
    if (T != Ty || (!T->isFloatTy() && !T->isDoubleTy()))
      return false;
    uint64_t Offset =
        Address == P
            ? 0
            : cast<ConstantInt>(cast<GetElementPtrInst>(Address)->getOperand(1))
                  ->getZExtValue();
    if (Offset % (T->isFloatTy() ? 4 : 8))
      return false;
    unsigned Idx = 0;
    while (Idx < Fields.size() && Fields[Idx].Offset != Offset)
      ++Idx;
    if (IsLoad) {
      if (I.getParent() != H || Idx != Fields.size() || Idx >= 8 ||
          !I.hasMetadata(LLVMContext::MD_noundef))
        return false;
      Fields.push_back({Offset});
    } else {
      if (Idx == Fields.size() ||
          (I.getParent() == Then && !Fields[Idx].Written))
        return false;
      Fields[Idx].Written = true;
    }
    Access[&I] = Idx;
    return true;
  };
  SmallVector<Instruction *, 16> Ops;
  SmallPtrSet<Value *, 16> Local;
  for (BasicBlock *BB : {H, Then}) {
    if (!BB)
      break;
    for (Instruction &I : *BB) {
      if (&I == P || &I == IC ||
          isa<GetElementPtrInst, CondBrInst, UncondBrInst>(I))
        continue;
      if (Ops.size() >= 48)
        return false;
      if (auto *Load = dyn_cast<LoadInst>(&I)) {
        if (!RecordField(I, Load->getPointerOperand(), I.getType(), true))
          return false;
      } else if (auto *Store = dyn_cast<StoreInst>(&I)) {
        Value *V = Store->getValueOperand();
        if ((!isa<ConstantFP>(V) && !Local.contains(V)) ||
            !RecordField(I, Store->getPointerOperand(), V->getType(), false))
          return false;
      } else {
        switch (I.getOpcode()) {
        case Instruction::FAdd:
        case Instruction::FSub:
        case Instruction::FMul:
        case Instruction::FNeg:
        case Instruction::FCmp:
          break;
        default:
          return false;
        }
        if (I.getFastMathFlags().any())
          return false;
        for (Value *V : I.operands())
          if (!isa<ConstantFP>(V) && !Local.contains(V))
            return false;
      }
      Ops.push_back(&I);
      Local.insert(&I);
    }
  }
  if (Fields.empty())
    return false;
  // Several independent physical vectors hide the latency of the recurrence.
  const unsigned Width = Ty->isFloatTy() ? 32 : 16;
  auto *Pre = Outer.getLoopPredecessor(), *OH = Outer.getHeader();
  Function *F = OH->getParent();
  auto Block = [&](StringRef Name) {
    return BasicBlock::Create(F->getContext(), Name, F, OH);
  };
  auto *Entry = Block("sweep.init"), *Group = Block("sweep.load");
  auto *Kernel = Block("sweep.step"), *Result = Block("sweep.store");
  auto *Tail = Block("sweep.tail");
  IRBuilder<> B(Entry);
  // Reserve 1..Width records for the original scalar loop.
  Value *N = B.CreateAnd(B.CreateSub(Count, B.getInt64(1)),
                         B.getInt64(-uint64_t(Width)));
  Value *Limit =
      B.CreateInBoundsPtrAdd(Start, B.CreateMul(N, B.getInt64(Stride)));
  B.CreateCondBr(B.CreateIsNull(N), Tail, Group);
  B.SetInsertPoint(Group);
  auto *Base = B.CreatePHI(P->getType(), 2);
  Base->addIncoming(Start, Entry);
  auto *VT = FixedVectorType::get(Ty, Width);
  for (auto &Field : Fields) {
    SmallVector<Constant *, 32> Offsets;
    for (unsigned I = 0; I < Width; ++I)
      Offsets.push_back(B.getInt64(I * Stride + Field.Offset));
    Field.Ptrs = B.CreateInBoundsPtrAdd(Base, ConstantVector::get(Offsets));
    Field.State = B.CreateMaskedGather(VT, Field.Ptrs, Align(1));
  }
  B.CreateBr(Kernel);
  B.SetInsertPoint(Kernel);
  auto *Step = B.CreatePHI(Trip->getType(), 2);
  Step->addIncoming(ConstantInt::get(Trip->getType(), 0), Group);
  for (auto &Field : Fields) {
    if (!Field.Written)
      continue;
    Field.Phi = B.CreatePHI(VT, 2);
    Field.Phi->addIncoming(Field.State, Group);
    Field.State = Field.Phi;
  }
  // Snapshot exactly one state per field. All operations are lane-local,
  // and a conditional update selects between new and previously stored values.
  DenseMap<Value *, Value *> Map;
  auto Widen = [&](Value *V) -> Value * {
    if (auto *C = dyn_cast<ConstantFP>(V))
      return ConstantVector::getSplat(ElementCount::getFixed(Width), C);
    return Map.lookup(V);
  };
  for (auto *I : Ops) {
    if (isa<LoadInst>(I))
      Map[I] = Fields[Access.lookup(I)].State;
    else if (auto *S = dyn_cast<StoreInst>(I)) {
      auto &Field = Fields[Access.lookup(I)];
      auto *V = Widen(S->getValueOperand());
      if (I->getParent() == Then)
        V = B.CreateSelect(Widen(Condition), V, Field.State);
      Field.State = V;
    } else if (auto *C = dyn_cast<FCmpInst>(I))
      Map[I] = B.CreateFCmp(C->getPredicate(), Widen(C->getOperand(0)),
                            Widen(C->getOperand(1)));
    else if (I->getOpcode() == Instruction::FNeg)
      Map[I] = B.CreateFNeg(Widen(I->getOperand(0)));
    else
      Map[I] = B.CreateBinOp(cast<BinaryOperator>(I)->getOpcode(),
                             Widen(I->getOperand(0)), Widen(I->getOperand(1)));
  }
  for (auto &Field : Fields)
    if (Field.Written)
      Field.Phi->addIncoming(Field.State, Kernel);
  auto *StepNext = B.CreateAdd(Step, ConstantInt::get(Trip->getType(), 1));
  Step->addIncoming(StepNext, Kernel);
  B.CreateCondBr(B.CreateICmpEQ(StepNext, Trip), Result, Kernel);
  B.SetInsertPoint(Result);
  for (auto &Field : Fields)
    if (Field.Written)
      B.CreateMaskedScatter(Field.State, Field.Ptrs, Align(1));
  auto *Advance = B.CreateInBoundsPtrAdd(Base, B.getInt64(Width * Stride));
  Base->addIncoming(Advance, Result);
  B.CreateCondBr(B.CreateICmpEQ(Advance, Limit), Tail, Group);
  B.SetInsertPoint(Tail);
  B.CreateBr(OH);
  Pre->getTerminator()->replaceSuccessorWith(OH, Entry);
  OH->replacePhiUsesWith(Pre, Tail);
  P->setIncomingValueForBlock(OH, Limit);
  return true;
}

// Block repeated, independent traversals of a contiguous array. Each
// (record, sweep) executes the original body in its original per-record order.
bool tileIndependentSweeps(Loop &Outer, const DataLayout &DL, bool Vectorize) {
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
      } else if (&I != P && !isa<UncondBrInst, CondBrInst>(I) &&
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

  if (Vectorize && vectorSweep(Outer, Inner, P, IC, Start, Bytes->getOperand(0),
                               Trip, Stride))
    return true;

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
  bool Vectorize;
  explicit IndependentSweeps(bool Vectorize) : Vectorize(Vectorize) {}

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
      if (tileIndependentSweeps(*L, F.getDataLayout(), Vectorize))
        return PreservedAnalyses::none();
    return PreservedAnalyses::all();
  }
};
} // namespace
