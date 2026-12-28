#pragma once

#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/SimplifyQuery.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/PassManager.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Transforms/Scalar/ADCE.h"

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

// A cyclic integer recurrence can still have a definite value on each
// execution. Only accept constant or noundef seeds and total arithmetic.
bool definedIndex(Value *Index) {
  SmallVector<Value *, 16> Work{Index};
  SmallPtrSet<Value *, 32> Seen;
  while (!Work.empty()) {
    Value *V = Work.pop_back_val();
    if (!Seen.insert(V).second || isGuaranteedNotToBeUndefOrPoison(V))
      continue;
    if (Seen.size() > 64 || !V->getType()->isIntegerTy(64))
      return false;
    if (auto *P = dyn_cast<PHINode>(V)) {
      if (P->getNumIncomingValues() != 2)
        return false;
      Work.append(P->incoming_values().begin(), P->incoming_values().end());
      continue;
    }
    auto *I = dyn_cast<BinaryOperator>(V);
    if (!I || canCreateUndefOrPoison(cast<Operator>(I), false))
      return false;
    if (I->hasPoisonGeneratingFlags()) {
      // Only a product of two small unsigned residues may use nowrap.
      if (I->getOpcode() != Instruction::Mul)
        return false;
      for (Value *X : I->operands()) {
        auto *R = dyn_cast<BinaryOperator>(X);
        if (!R || R->getOpcode() != Instruction::URem)
          return false;
        auto *C = dyn_cast<ConstantInt>(R->getOperand(1));
        if (!C || C->isZero() || C->getZExtValue() > (1ULL << 31))
          return false;
      }
    }
    Work.push_back(I->getOperand(0));
    Work.push_back(I->getOperand(1));
  }
  return true;
}

// A completed inbounds+nuw load witnesses the allocation through its field,
// independently of any comparison to a potentially unrelated limit.
// Never carry the witness across a call, lifetime or synchronization
// boundary, nor when the table base changes.
bool witnessRange(Loop &L, GetElementPtrInst &G, const DominatorTree &DT,
                  SmallPtrSetImpl<BasicBlock *> &Kills) {
  auto *Read = dyn_cast<LoadInst>(G.getPointerOperand());
  if (!Read || !Read->isSimple() || Read->getParent() != G.getParent() ||
      !isa<AllocaInst>(getUnderlyingObject(Read->getPointerOperand())) ||
      !L.isLoopInvariant(Read->getPointerOperand()) || !L.isInnermost() ||
      L.getNumBlocks() > 24 || !L.getLoopLatch() ||
      (G.getParent() != L.getHeader() &&
       G.getParent()->getSinglePredecessor() != L.getHeader()) ||
      !DT.dominates(&G, L.getLoopLatch()->getTerminator()) ||
      !definedIndex(G.getOperand(1)))
    return false;
  for (auto *BB : L.blocks()) {
    if (BB->isEHPad() || BB->hasAddressTaken())
      return false;
    for (auto &I : *BB) {
      if (auto *S = dyn_cast<StoreInst>(&I); S && S->isSimple())
        continue;
      if (auto *LD = dyn_cast<LoadInst>(&I); LD && LD->isSimple())
        continue;
      if (auto *Intr = dyn_cast<IntrinsicInst>(&I)) {
        auto ID = Intr->getIntrinsicID();
        if (ID == Intrinsic::assume && !Intr->hasOperandBundles())
          continue;
        if (ID == Intrinsic::experimental_noalias_scope_decl)
          continue;
        if (ID == Intrinsic::memcpy && !cast<MemCpyInst>(Intr)->isVolatile())
          continue;
      }
      if (I.mayReadOrWriteMemory() || isa<CallBase, FenceInst>(I))
        Kills.insert(BB);
    }
  }
  return !Kills.contains(G.getParent());
}

Value *boundedHint(Loop &L, IRBuilder<> &B, Value *Base, Value *Index,
                   Value *Next, const SmallPtrSetImpl<BasicBlock *> &Kills) {
  DenseMap<BasicBlock *, PHINode *> Incoming;
  DenseMap<BasicBlock *, Value *> Outgoing;
  for (auto *BB : L.blocks()) {
    auto *Phi =
        PHINode::Create(Index->getType(), pred_size(BB), "extent", BB->begin());
    Incoming[BB] = Phi;
    Outgoing[BB] =
        Kills.contains(BB) ? static_cast<Value *>(B.getInt64(0)) : Phi;
  }
  auto *Previous =
      PHINode::Create(Base->getType(), 2, "previous", L.getHeader()->begin());
  Previous->addIncoming(
      ConstantPointerNull::get(cast<PointerType>(Base->getType())),
      L.getLoopPredecessor());
  Previous->addIncoming(Base, L.getLoopLatch());
  auto *Block = B.GetInsertBlock();
  auto *Prior = B.CreateSelect(B.CreateICmpEQ(Previous, Base), Incoming[Block],
                               B.getInt64(0));
  // Index is itself witnessed by the immediately following load. The hint uses
  // the same constant field offset, so every smaller record is in range too.
  auto *High = B.CreateSelect(B.CreateICmpULT(Prior, Index), Index, Prior);
  Outgoing[Block] = High;
  for (auto *BB : L.blocks())
    for (auto *Pred : predecessors(BB))
      Incoming[BB]->addIncoming(
          L.contains(Pred) ? Outgoing.lookup(Pred) : B.getInt64(0), Pred);
  return B.CreateSelect(B.CreateICmpULT(Next, High), Next, Index);
}

// A wide initializer can exhaust the generic nonzero query's use budget.
// A direct null check still proves the allocation succeeded on this edge.
bool checkedAllocation(Value *Base, const BasicBlock *Use,
                       const DominatorTree &DT) {
  auto *Alloc = dyn_cast<CallInst>(Base);
  if (!Alloc || !Alloc->hasRetAttr(Attribute::NoUndef))
    return false;
  auto *From = Alloc->getParent();
  auto *Br = dyn_cast<CondBrInst>(From->getTerminator());
  auto *Cmp = Br ? dyn_cast<ICmpInst>(Br->getCondition()) : nullptr;
  if (!Cmp || !Cmp->isEquality() || Cmp->getOperand(0) != Base ||
      !isa<ConstantPointerNull>(Cmp->getOperand(1)))
    return false;
  auto *Success = Br->getSuccessor(Cmp->getPredicate() == ICmpInst::ICMP_EQ);
  return DT.dominates(BasicBlockEdge(From, Success), Use);
}

bool prefetchIndex(GetElementPtrInst &G, Loop &L, const DominatorTree &DT,
                   bool &Reused) {
  if (!G.getType()->isPointerTy() ||
      !G.getPointerOperand()->getType()->isPointerTy() ||
      G.getNumIndices() != 1 || G.getAddressSpace() != 0 || !G.isInBounds() ||
      !G.hasNoUnsignedWrap())
    return false;
  auto *Index = dyn_cast<BinaryOperator>(G.getOperand(1));
  if (!Index || !Index->getType()->isIntegerTy(64))
    return false;
  auto *Base = G.getPointerOperand();
  auto *Bound = dyn_cast<ConstantInt>(Index->getOperand(1));
  const auto &DL = G.getModule()->getDataLayout();
  TypeSize Size = DL.getTypeAllocSize(G.getSourceElementType());
  if (!Bound || Size.isScalable() || !Size || Size > 64 ||
      !isGuaranteedNotToBeUndefOrPoison(Base) ||
      (!isKnownNonZero(Base, SimplifyQuery(DL, &DT, nullptr, &G)) &&
       !checkedAllocation(Base, G.getParent(), DT)))
    return false;
  bool Dynamic = Index->getOpcode() == Instruction::UDiv;
  if (Dynamic) {
    if (Bound->getZExtValue() < 4096)
      return false;
  } else {
    auto *Alloc = dyn_cast<CallInst>(Base);
    if (Index->getOpcode() != Instruction::And ||
        Bound->getZExtValue() < 65536 || !Alloc ||
        !Alloc->getCalledFunction() || !Alloc->hasRetAttr(Attribute::NoAlias) ||
        (Alloc->getCalledFunction()->getAttributes().getAllocKind() &
         AllocFnKind::Alloc) == AllocFnKind::Unknown ||
        Bound->getZExtValue() >=
            Alloc->getRetDereferenceableOrNullBytes() / Size.getFixedValue())
      return false;
  }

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

  SmallPtrSet<BasicBlock *, 16> Kills;
  if (Dynamic && (Phis.size() != 1 || !witnessRange(L, G, DT, Kills)))
    return false;

  // An innermost recurrence with a defined seed computes the same indices
  // for both prefetch and access. Reuse its integer results while leaving the
  // original bounds checks, loads and exceptional exits in place.
  bool Reuse = Dynamic && Index->getParent() == L.getHeader() &&
               Step->getParent() == L.getHeader() && Index != Step &&
               !G.getFunction()->hasFnAttribute(Attribute::ReturnsTwice) &&
               DL.getAllocaAddrSpace() == 0;
  if (Reuse)
    for (auto *BB : L.blocks())
      for (auto &I : *BB)
        if (auto *C = dyn_cast<CallBase>(&I))
          if (C->isInlineAsm() || C->hasFnAttr(Attribute::ReturnsTwice) ||
              C->getIntrinsicID() == Intrinsic::eh_sjlj_setjmp)
            return false;
  IRBuilder<> B(Init->getTerminator());
  Value *Ahead = B.CreateFreeze(Seed);
  constexpr unsigned Width = 16;
  static_assert(Width != 0 && (Width & (Width - 1)) == 0);
  Value *Cell = nullptr;
  Value *Actual = Index;
  if (Reuse) {
    // On entry to iteration t, the ring contains indices t..t+Width-1.
    // Replace the consumed cell only on the path through G, which
    // dominates the loop latch. All predictions use total arithmetic.
    auto *Ty = B.getInt64Ty();
    auto *First = &*G.getFunction()->getEntryBlock().getFirstInsertionPt();
    B.SetInsertPoint(First);
    auto *Queue = B.CreateAlloca(Ty, B.getInt64(Width), "indices");
    auto *Prime =
        Init->splitBasicBlock(Init->getTerminator()->getIterator(), "prime");
    B.SetInsertPoint(Prime->getTerminator());
    auto *I = B.CreatePHI(Ty, 2);
    auto *V = B.CreatePHI(Ty, 2);
    I->addIncoming(B.getInt64(0), Init);
    V->addIncoming(Ahead, Init);
    B.CreateStore(Expr.evaluate(B, V, Index),
                  B.CreateInBoundsGEP(Ty, Queue, I));
    Ahead = Expr.evaluate(B, V, Step);
    auto *N = B.CreateAdd(I, B.getInt64(1));
    V->addIncoming(Ahead, Prime);
    I->addIncoming(N, Prime);
    auto *Old = Prime->getTerminator();
    B.CreateCondBr(B.CreateICmpULT(N, B.getInt64(Width)), Prime, L.getHeader());
    Old->eraseFromParent();
    auto *Pos = PHINode::Create(Ty, 2, "position", L.getHeader()->begin());
    Pos->addIncoming(B.getInt64(0), Prime);
    B.SetInsertPoint(Index);
    Cell = B.CreateInBoundsGEP(Ty, Queue, Pos);
    Actual = B.CreateLoad(Ty, Cell);
    auto *After =
        B.CreateAnd(B.CreateAdd(Pos, B.getInt64(1)), B.getInt64(Width - 1));
    Pos->addIncoming(After, L.getLoopLatch());
    Reused = true;
  } else {
    for (unsigned i = 0; i < (Dynamic ? Width : 12u); ++i)
      Ahead = Expr.evaluate(B, Ahead, Step);
  }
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
  if (Reuse) {
    Index->replaceAllUsesWith(Actual);
    B.CreateStore(Next, Cell);
  }
  if (Dynamic)
    Next = boundedHint(L, B, Base, Actual, Next, Kills);
  auto *Addr = B.CreateGEP(G.getSourceElementType(), Base, Next);
  if (Dynamic && Offset)
    Addr = B.CreatePtrAdd(Addr, B.getInt64(Offset));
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
    bool Reused = false;
    auto &LI = AM.getResult<LoopAnalysis>(F);
    auto &DT = AM.getResult<DominatorTreeAnalysis>(F);
    for (auto &BB : F) {
      auto *L = LI.getLoopFor(&BB);
      if (!L || BB.isEHPad() || BB.hasAddressTaken())
        continue;
      for (auto &I : BB)
        if (auto *G = dyn_cast<GetElementPtrInst>(&I);
            G && prefetchIndex(*G, *L, DT, Reused)) {
          if (Reused) {
            // The original recurrence may now form a dead cycle.
            AM.invalidate(F, PreservedAnalyses::none());
            ADCEPass().run(F, AM);
          }
          return PreservedAnalyses::none();
        }
    }
    return PreservedAnalyses::all();
  }
};
} // namespace
