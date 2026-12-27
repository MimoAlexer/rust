// Group byte-slice reductions ahead of linear-probing updates. The array
// descriptors and the table must not overlap. The original probes still run
// in order, and a potentially full table falls back to one key at a time.
#pragma once

#include "llvm/Analysis/AliasAnalysis.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/TargetLibraryInfo.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/PatternMatch.h"
#include "llvm/Passes/PassBuilder.h"

namespace {
namespace table_lookups {
using namespace llvm;
using namespace llvm::PatternMatch;

struct Distribution {
  Loop &Outer;
  BasicBlock *H, *Pre, *Latch, *Join, *Exit;
  PHINode *Index, *P, *Distinct;
  Value *Next, *End, *Base;
  LoadInst *Ptr, *Len;
  GetElementPtrInst *Slot;
  uint64_t Capacity;
  Distribution(Loop &L) : Outer(L) {}
  // Match a stream of (byte pointer, length) pairs. The prefix reduces
  // each byte slice to an index; the suffix probes a table and updates
  // a marker. Refuse all additional exits and loop-carried state.
  bool matchNest() {
    H = Outer.getHeader();
    Pre = Outer.getLoopPredecessor();
    Latch = Outer.getLoopLatch();
    if (!Pre || !Latch || Outer.getExitingBlock() != Latch ||
        Outer.getSubLoops().size() != 2 || Outer.getNumBlocks() != 10 ||
        H->size() != 9 || Latch->size() != 3 ||
        std::distance(H->phis().begin(), H->phis().end()) != 2 ||
        std::distance(Latch->phis().begin(), Latch->phis().end()) != 1 ||
        !isa<CondBrInst>(Pre->getTerminator()))
      return false;
    auto *L = dyn_cast<CondBrInst>(Latch->getTerminator());
    if (!L || L->getSuccessor(1) != H)
      return false;
    Exit = L->getSuccessor(0);
    auto *Cmp = dyn_cast<ICmpInst>(L->getCondition());
    if (!Cmp || Cmp->getParent() != Latch || !Cmp->hasOneUse() ||
        Cmp->getPredicate() != ICmpInst::ICMP_EQ)
      return false;
    Next = Cmp->getOperand(0);
    End = Cmp->getOperand(1);
    auto *Advance = dyn_cast<GetElementPtrInst>(Next);
    if (!Advance || !Advance->hasNUses(2) || Advance->getParent() != H ||
        !Outer.isLoopInvariant(End))
      return false;
    P = dyn_cast<PHINode>(Advance->getPointerOperand());
    if (!P || P->getNumIncomingValues() != 2 || P->getParent() != H ||
        P->getIncomingValueForBlock(Latch) != Next)
      return false;
    Distinct = dyn_cast<PHINode>(&H->front());
    if (!Distinct || Distinct->getNumIncomingValues() != 2 || Distinct == P ||
        !Distinct->hasNUses(2) || !Distinct->getType()->isIntegerTy(64))
      return false;
    Ptr = Len = nullptr;
    for (auto &I : *H)
      if (auto *Load = dyn_cast<LoadInst>(&I)) {
        if (Load->getType()->isPointerTy())
          Ptr = Load;
        if (Load->getType()->isIntegerTy(64))
          Len = Load;
      }
    auto *Br = dyn_cast<CondBrInst>(H->getTerminator());
    if (!Ptr || !Len || !Br || P->getType() != Ptr->getType())
      return false;
    Join = Br->getSuccessor(0);
    if (!Outer.contains(Join) || !Outer.contains(Br->getSuccessor(1)) ||
        Join == H || Join == Br->getSuccessor(1))
      return false;
    Index = dyn_cast<PHINode>(&Join->front());
    if (!Index || !Index->getType()->isIntegerTy(64) ||
        Index->getNumIncomingValues() != 2)
      return false;
    Slot = dyn_cast<GetElementPtrInst>(Index->getNextNode());
    if (!Slot || Slot->getNumIndices() != 1 || Slot->getOperand(1) != Index)
      return false;
    Base = Slot->getPointerOperand();
    auto *M = dyn_cast<BinaryOperator>(
        Index->getIncomingValue(Index->getIncomingBlock(0) == H));
    if (!M || !M->hasOneUse() || M->getOpcode() != Instruction::And)
      return false;
    auto *C = dyn_cast<ConstantInt>(M->getOperand(1));
    if (!C || !C->getValue().isMask() || C->isNegative())
      return false;
    Capacity = C->getZExtValue() + 1;
    return Capacity >= 1024;
  }
  static bool equalBranch(BasicBlock *BB, Value *V, Value *Other,
                          BasicBlock *Yes, BasicBlock *No) {
    auto *Br = dyn_cast<CondBrInst>(BB->getTerminator());
    if (!Br || Br->getSuccessor(0) != Yes || Br->getSuccessor(1) != No)
      return false;
    auto *Cmp = dyn_cast<ICmpInst>(Br->getCondition());
    return Cmp && Cmp->getPredicate() == ICmpInst::ICMP_EQ &&
           Cmp->getOperand(0) == V && Cmp->getOperand(1) == Other;
  }
  static bool jump(BasicBlock *From, BasicBlock *To) {
    return isa<UncondBrInst>(From->getTerminator()) &&
           From->getSingleSuccessor() == To;
  }
  static bool phi(PHINode *N, BasicBlock *A, Value *X, BasicBlock *B,
                  Value *Y) {
    return N && N->getNumIncomingValues() == 2 &&
           N->getBasicBlockIndex(A) >= 0 && N->getBasicBlockIndex(B) >= 0 &&
           N->getIncomingValueForBlock(A) == X &&
           N->getIncomingValueForBlock(B) == Y;
  }
  static bool bytes(Value *Addr, Value *Ptr, Value *Off) {
    auto *G = dyn_cast<GetElementPtrInst>(Addr);
    return G && G->isInBounds() && G->hasNoUnsignedWrap() &&
           G->getNumIndices() == 1 &&
           G->getSourceElementType()->isIntegerTy(8) &&
           G->getPointerOperand() == Ptr && G->getOperand(1) == Off;
  }
  static bool field(Value *Addr, Value *Ptr, uint64_t &Offset) {
    if (Addr == Ptr) {
      Offset = 0;
      return true;
    }
    auto *G = dyn_cast<GetElementPtrInst>(Addr);
    if (!G || G->getNumIndices() != 1)
      return false;
    auto *Off = dyn_cast<ConstantInt>(G->getOperand(1));
    if (!Off || !Off->getType()->isIntegerTy(64) || !bytes(Addr, Ptr, Off))
      return false;
    Offset = Off->getZExtValue();
    return true;
  }
  bool record(Value *Addr, Value *Idx) {
    auto *G = dyn_cast<GetElementPtrInst>(Addr);
    return G && G->isInBounds() && G->hasNoUnsignedWrap() &&
           G->getNumIndices() == 1 && G->getPointerOperand() == Base &&
           G->getSourceElementType() == Slot->getSourceElementType() &&
           G->getOperand(1) == Idx;
  }
  bool storeFits(StoreInst *S, Value *Addr, uint64_t &Offset, uint64_t Size) {
    if (!S->isSimple() || !field(S->getPointerOperand(), Addr, Offset) ||
        Offset >= Size)
      return false;
    Type *T = S->getValueOperand()->getType();
    if (!T->isIntegerTy() && !T->isPointerTy())
      return false;
    return H->getDataLayout().getTypeStoreSize(T).getFixedValue() <=
           Size - Offset;
  }
  // The destination is a fresh, disjoint allocation. Every record starts
  // with an empty marker, established by a complete counted initialization.
  bool initialized(uint64_t Size, uint64_t Offset, Type *Marker, Value *Start,
                   Value *Count) {
    auto *Alloc = dyn_cast<CallInst>(Base);
    if (!Alloc || !Alloc->getCalledFunction() ||
        !Alloc->hasRetAttr(Attribute::NoAlias) ||
        !Alloc->hasRetAttr(Attribute::NoUndef) ||
        (Alloc->getCalledFunction()->getAttributes().getAllocKind() &
         AllocFnKind::Alloc) == AllocFnKind::Unknown ||
        Alloc->getRetDereferenceableOrNullBytes() / Size < Capacity)
      return false;
    if (Alloc->isInlineAsm() || Alloc->hasOperandBundles() ||
        Alloc->canReturnTwice() || !Alloc->doesNotThrow() ||
        Alloc->getCalledFunction()->isVarArg() ||
        (Alloc->getCalledFunction()->getAttributes().getAllocKind() &
         (AllocFnKind::Realloc | AllocFnKind::Free)) != AllocFnKind::Unknown)
      return false;
    for (auto &A : Alloc->args())
      if (!A->getType()->isIntegerTy())
        return false;
    auto *AB = Alloc->getParent();
    for (auto *V : {Start, Count}) {
      if (isa<Argument>(V)) continue;
      auto *I = dyn_cast<Instruction>(V);
      if (!I || I->getParent() != AB || !I->comesBefore(Alloc))
        return false;
    }
    auto *Init = Pre->getSinglePredecessor();
    if (!Init || Init == AB || Init->hasAddressTaken() ||
        Pre->hasAddressTaken() || pred_size(Init) != 2 ||
        !is_contained(predecessors(Init), AB) ||
        !is_contained(predecessors(Init), Init))
      return false;
    auto *Guard = dyn_cast<CondBrInst>(AB->getTerminator());
    if (!Guard || Guard->getSuccessor(1) != Init ||
        Guard->getSuccessor(0) == Init ||
        !equalBranch(
            AB, Base,
            ConstantPointerNull::get(cast<PointerType>(Base->getType())),
            Guard->getSuccessor(0), Init))
      return false;
    for (auto It = std::next(Alloc->getIterator()); It != AB->end(); ++It)
      if (!isa<ICmpInst, CondBrInst>(*It))
        return false;
    auto *IV = dyn_cast<PHINode>(&Init->front());
    if (!IV || !IV->getType()->isIntegerTy(64))
      return false;
    auto *Inc = dyn_cast<BinaryOperator>(IV->getIncomingValueForBlock(Init));
    if (!Inc || !match(Inc, m_Add(m_Specific(IV), m_One())) ||
        !match(IV->getIncomingValueForBlock(AB), m_Zero()) ||
        !equalBranch(Init, Inc, ConstantInt::get(IV->getType(), Capacity), Pre,
                     Init))
      return false;
    Value *Rec = nullptr;
    bool Found = false;
    for (auto &I : *Init) {
      if (record(&I, IV))
        Rec = &I;
      if (auto *S = dyn_cast<StoreInst>(&I)) {
        uint64_t Off;
        if (!Rec || !storeFits(S, Rec, Off, Size) ||
            !isa<Constant>(S->getValueOperand()))
          return false;
        if (Off == Offset && S->getValueOperand()->getType() == Marker &&
            match(S->getValueOperand(), m_Zero()))
          Found = true;
        else if (Off < Offset + H->getDataLayout()
                                    .getTypeStoreSize(Marker)
                                    .getFixedValue() &&
                 Off + H->getDataLayout()
                             .getTypeStoreSize(S->getValueOperand()->getType())
                             .getFixedValue() >
                     Offset)
          return false;
      } else if (!isa<BinaryOperator, ICmpInst, GetElementPtrInst, CondBrInst>(
                     I) &&
                 &I != IV)
        return false;
    }
    return Found;
  }
  // Verify a complete linear probe modulo a power of two. Before a batch
  // of W lookups the number of occupied records is at most Distinct, and
  // each insertion consumes at most one vacancy. If fewer than W vacancies
  // can be proved, execute one lookup at a time, as in the original loop.
  bool legal(AAResults &AA, const TargetLibraryInfo &TLI) {
    auto &DL = H->getDataLayout();
    if (DL.getAllocaAddrSpace() != 0 || DL.getIndexSizeInBits(0) != 64 ||
        DL.getPointerSizeInBits(0) != 64 || DL.isNonIntegralAddressSpace(0) ||
        DL.hasUnstableRepresentation(0U) || DL.hasExternalState(0U))
      return false;
    if (!P->getType()->isPointerTy() ||
        P->getType()->getPointerAddressSpace() ||
        !Ptr->getType()->isPointerTy() ||
        Ptr->getType()->getPointerAddressSpace() ||
        !Base->getType()->isPointerTy() ||
        Base->getType()->getPointerAddressSpace())
      return false;
    auto C = [&](uint64_t N) { return ConstantInt::get(Len->getType(), N); };
    auto *Start = P->getIncomingValueForBlock(Pre);
    auto *EndPtr = dyn_cast<GetElementPtrInst>(End);
    if (!EndPtr || EndPtr->getNumIndices() != 1 || !bytes(Next, P, C(16)) ||
        !bytes(End, Start, EndPtr->getOperand(1)) ||
        Ptr->getPointerOperand() != P ||
        !bytes(Len->getPointerOperand(), P, C(8)))
      return false;
    auto *Scale = dyn_cast<BinaryOperator>(EndPtr->getOperand(1));
    if (!Scale || Scale->getOpcode() != Instruction::Shl ||
        Scale->getParent() != Pre || EndPtr->getParent() != Pre ||
        !Scale->hasOneUse() || !EndPtr->hasOneUse() ||
        !Scale->hasNoUnsignedWrap() || !Scale->hasNoSignedWrap() ||
        !match(Scale, m_Shl(m_Value(), m_Specific(C(4)))))
      return false;
    auto *N = Scale->getOperand(0);
    if (!equalBranch(Pre, N, C(0), Exit, H) ||
        cast<Instruction>(
            cast<CondBrInst>(Pre->getTerminator())->getCondition())
                ->getParent() != Pre ||
        !equalBranch(Latch, Next, End, Exit, H))
      return false;
    for (auto &I : *Pre)
      if (!isa<GetElementPtrInst, BinaryOperator, ICmpInst, CondBrInst>(I))
        return false;
    auto *Hash = cast<CondBrInst>(H->getTerminator())->getSuccessor(1);
    auto *HashBr = dyn_cast<CondBrInst>(Hash->getTerminator());
    if (!HashBr || HashBr->getSuccessor(1) != Hash ||
        !equalBranch(H, Len, C(0), Join, Hash))
      return false;
    auto *MaskBlock = HashBr->getSuccessor(0);
    if (!jump(MaskBlock, Join) || MaskBlock->getSinglePredecessor() != Hash ||
        pred_size(Join) != 2 || pred_size(Hash) != 2 ||
        !Outer.contains(MaskBlock))
      return false;
    auto *EmptyKey = dyn_cast<ConstantInt>(Index->getIncomingValueForBlock(H));
    auto *Key =
        dyn_cast<BinaryOperator>(Index->getIncomingValueForBlock(MaskBlock));
    if (MaskBlock->size() != 2 || !EmptyKey ||
        EmptyKey->getZExtValue() >= Capacity || !Key ||
        !match(Key, m_And(m_Value(), m_Specific(C(Capacity - 1)))))
      return false;
    auto *HC = dyn_cast<ICmpInst>(HashBr->getCondition());
    if (!HC || HC->getPredicate() != ICmpInst::ICMP_EQ ||
        !bytes(HC->getOperand(1), Ptr, Len))
      return false;
    auto *Inc = dyn_cast<GetElementPtrInst>(HC->getOperand(0));
    if (!Inc)
      return false;
    auto *Iter = dyn_cast<PHINode>(Inc->getPointerOperand());
    if (!Iter || Iter->getParent() != Hash || !phi(Iter, H, Ptr, Hash, Inc) ||
        !bytes(Inc, Iter, C(1)))
      return false;
    auto *SlotBr = dyn_cast<CondBrInst>(Join->getTerminator());
    if (!SlotBr ||
        std::distance(Join->phis().begin(), Join->phis().end()) != 1 ||
        !record(Slot, Index))
      return false;
    auto *Insert = SlotBr->getSuccessor(0), *Check = SlotBr->getSuccessor(1);
    auto *CB = dyn_cast<CondBrInst>(Check->getTerminator());
    if (!CB || !Outer.contains(Check) || !Outer.contains(Insert))
      return false;
    auto *Equal = CB->getSuccessor(0), *Probe = CB->getSuccessor(1);
    auto *EqBr = dyn_cast<CondBrInst>(Equal->getTerminator());
    if (!Outer.contains(Equal) || !Outer.contains(Probe) || !EqBr ||
        EqBr->getSuccessor(1) != Probe)
      return false;
    auto *Hit = EqBr->getSuccessor(0);
    SmallPtrSet<BasicBlock *, 16> Shape{H,     Hash,  MaskBlock, Join, Check,
                                        Equal, Probe, Insert,    Hit,  Latch};
    if (Shape.size() != Outer.getNumBlocks() || !jump(Hit, Latch) ||
        !jump(Insert, Latch))
      return false;
    for (auto *BB : Outer.blocks())
      if (!Shape.contains(BB) || BB->hasAddressTaken() || BB->isEHPad())
        return false;
    auto *Zero = dyn_cast<ICmpInst>(SlotBr->getCondition());
    if (!Zero)
      return false;
    auto *Flag = dyn_cast<LoadInst>(Zero->getOperand(0));
    if (!Flag || !Flag->getType()->isIntegerTy() || Flag->getParent() != Join)
      return false;
    auto *Z = ConstantInt::get(Flag->getType(), 0);
    uint64_t Off;
    auto Size = DL.getTypeAllocSize(Slot->getSourceElementType());
    if (Size.isScalable() || !Size || Size > 128 ||
        !field(Flag->getPointerOperand(), Slot, Off) ||
        !equalBranch(Join, Flag, Z, Insert, Check) ||
        !initialized(Size.getFixedValue(), Off, Flag->getType(), Start, N))
      return false;
    auto *ProbeBr = dyn_cast<CondBrInst>(Probe->getTerminator());
    if (!ProbeBr)
      return false;
    auto *Cmp = dyn_cast<ICmpInst>(ProbeBr->getCondition());
    if (!Cmp)
      return false;
    auto *Other = dyn_cast<LoadInst>(Cmp->getOperand(0));
    if (!Other || Other->getParent() != Probe ||
        Other->getType() != Flag->getType() ||
        !equalBranch(Probe, Other, Z, Insert, Check))
      return false;
    auto *Record = dyn_cast<GetElementPtrInst>(Other->getPointerOperand());
    if (!Record)
      return false;
    if (Off) {
      if (!bytes(Record, Record->getPointerOperand(), C(Off)))
        return false;
      Record = dyn_cast<GetElementPtrInst>(Record->getPointerOperand());
    }
    if (!Record || Record->getNumIndices() != 1)
      return false;
    auto *Idx = Record->getOperand(1);
    PHINode *Prev = nullptr;
    if (!record(Record, Idx) ||
        !match(Idx, m_And(m_Add(m_Phi(Prev), m_One()),
                          m_Specific(C(Capacity - 1)))) ||
        Prev->getParent() != Check || !phi(Prev, Join, Index, Probe, Idx))
      return false;
    auto *Out = dyn_cast<PHINode>(Distinct->getIncomingValueForBlock(Latch));
    if (!Out || Out->getNumIncomingValues() != 2 || Out->getParent() != Latch ||
        !match(Distinct->getIncomingValueForBlock(Pre), m_Zero()) ||
        Out->getIncomingValueForBlock(Hit) != Distinct ||
        !match(Out->getIncomingValueForBlock(Insert),
               m_Add(m_Specific(Distinct), m_One())))
      return false;
    auto *Added =
        dyn_cast<BinaryOperator>(Out->getIncomingValueForBlock(Insert));
    if (!Added || Added->getParent() != Insert || !Added->hasOneUse())
      return false;
    for (auto *U : Distinct->users())
      if (U != Out && U != Added)
        return false;
    for (auto *U : P->users())
      if (!isa<Instruction>(U) || cast<Instruction>(U)->getParent() != H)
        return false;
    for (auto *U : Next->users())
      if (U != P &&
          U != cast<CondBrInst>(Latch->getTerminator())->getCondition())
        return false;
    // No calls other than a terminating, non-synchronizing read-only
    // comparison. No writable memory except the fresh table. Input and
    // accumulator states are independent; only pointer, length and the reduced
    // index cross phases.
    auto Producer = [&](BasicBlock *BB) {
      return BB == H || BB == Hash || BB == MaskBlock;
    };
    for (auto *BB : Outer.blocks())
      for (auto &I : *BB) {
        if (auto *Op = dyn_cast<BinaryOperator>(&I)) {
          if (!Op->getType()->isIntegerTy())
            return false;
          switch (Op->getOpcode()) {
          case Instruction::Add:
          case Instruction::Sub:
          case Instruction::Mul:
          case Instruction::And:
          case Instruction::Or:
          case Instruction::Xor:
            break;
          default:
            return false;
          }
        }
        if (auto *S = dyn_cast<StoreInst>(&I)) {
          if (BB != Insert && BB != Hit)
            return false;
          auto *A = S->getPointerOperand();
          if (auto *G = dyn_cast<GetElementPtrInst>(A))
            A = G->getPointerOperand();
          auto *Row = dyn_cast<PHINode>(A);
          uint64_t Field;
          if (!Row || Row->getParent() != (BB == Insert ? Insert : Check) ||
              !phi(Row, Join, Slot, Probe, Record) ||
              !storeFits(S, Row, Field, Size.getFixedValue()))
            return false;
        } else if (auto *L = dyn_cast<LoadInst>(&I)) {
          if (!L->isSimple() || !L->hasMetadata(LLVMContext::MD_noundef))
            return false;
          if (BB == Hash &&
              !AA.isNoAlias(MemoryLocation::get(L),
                            MemoryLocation::getBeforeOrAfter(Base)))
            return false;
          if (Producer(BB) && L != Ptr && L != Len &&
              (BB != Hash || L->getPointerOperand() != Iter ||
               !L->getType()->isIntegerTy(8)))
            return false;
        } else if (auto *Call = dyn_cast<CallInst>(&I)) {
          LibFunc LF;
          if (!Call->getCalledFunction() || !TLI.getLibFunc(*Call, LF) ||
              (LF != LibFunc_bcmp && LF != LibFunc_memcmp) || !TLI.has(LF) ||
              !Call->hasFnAttr(Attribute::NoFree) ||
              !Call->onlyAccessesArgMemory())
            return false;
          if (BB != Equal || !Call->onlyReadsMemory() ||
              !Call->doesNotThrow() || !Call->willReturn() ||
              !Call->hasFnAttr(Attribute::NoSync) ||
              !Call->hasFnAttr(Attribute::NoCallback) ||
              Call->hasOperandBundles() || Call->isConvergent() ||
              Call->isInlineAsm())
            return false;
        } else if (!isa<PHINode, ICmpInst, GetElementPtrInst, BinaryOperator,
                        ZExtInst, TruncInst, SelectInst, CondBrInst,
                        UncondBrInst>(I))
          return false;
        if (Producer(BB) && &I != Ptr && &I != Len && &I != Next &&
            &I != Distinct)
          for (auto *U : I.users())
            if (!isa<Instruction>(U) ||
                (!Producer(cast<Instruction>(U)->getParent()) && U != Index))
              return false;
      }
    return true;
  }
  // Fill a bounded buffer of reduced indices and issue nonfaulting hints
  // for their slots. Replay the original linear probes in the same order.
  void distribute() {
    constexpr unsigned Width = 64;
    auto *F = H->getParent();
    IRBuilder<> B(&*F->getEntryBlock().getFirstInsertionPt());
    auto *I64 = B.getInt64Ty();
    auto *Buffer = B.CreateAlloca(I64, B.getInt64(Width), "queue");
    auto *EndGEP = cast<GetElementPtrInst>(End);
    auto *Scale = cast<BinaryOperator>(EndGEP->getOperand(1));
    auto *Before =
        cast<ICmpInst>(cast<CondBrInst>(Pre->getTerminator())->getCondition());
    B.SetInsertPoint(&*Pre->getFirstInsertionPt());
    Value *StableStart = B.CreateFreeze(P->getIncomingValueForBlock(Pre));
    Value *StableCount = B.CreateFreeze(Scale->getOperand(0));
    // Distances in both directions prove that the two contiguous spans
    // are disjoint, without assuming that either end address cannot wrap.
    auto *A = B.CreatePtrToInt(StableStart, I64);
    auto *Table = B.CreatePtrToInt(Base, I64);
    auto *Bytes = B.CreateShl(StableCount, B.getInt64(4));
    uint64_t Stride = H->getDataLayout()
                          .getTypeAllocSize(Slot->getSourceElementType())
                          .getFixedValue();
    auto *Disjoint = B.CreateAnd(
        B.CreateICmpULE(StableCount, B.getInt64(UINT64_MAX / 16)),
        B.CreateAnd(B.CreateICmpUGE(B.CreateSub(Table, A), Bytes),
                    B.CreateICmpUGE(B.CreateSub(A, Table),
                                    B.getInt64(Capacity * Stride))));
    EndGEP->setOperand(0, StableStart);
    Scale->setOperand(0, StableCount);
    Before->setOperand(0, StableCount);
    P->setIncomingValueForBlock(Pre, StableStart);
    auto *Consume = Join->splitBasicBlock(Slot, "consume");
    auto *Tail = Latch->splitBasicBlock(Latch->getTerminator(), "tail");
    Value *DNext = Distinct->getIncomingValueForBlock(Tail);

    auto *Fill = PHINode::Create(I64, 3, "fill", H->begin());
    Fill->addIncoming(B.getInt64(0), Pre);
    Fill->addIncoming(B.getInt64(0), Tail);
    auto *Use = PHINode::Create(I64, 2, "read", Consume->begin());
    Use->addIncoming(B.getInt64(0), Join);
    auto *D = PHINode::Create(I64, 2, "count", Consume->begin());
    auto *Cursor = PHINode::Create(P->getType(), 2, "cursor", Consume->begin());
    auto *Start = PHINode::Create(P->getType(), 3, "start", H->begin());
    Start->addIncoming(P->getIncomingValueForBlock(Pre), Pre);
    Start->addIncoming(Next, Tail);
    Start->addIncoming(Start, Join);
    Cursor->addIncoming(Start, Join);
    B.SetInsertPoint(Slot);
    auto *Key = B.CreateLoad(I64, B.CreateInBoundsGEP(I64, Buffer, Use));
    auto *X = B.CreateAlignedLoad(Ptr->getType(), Cursor, Ptr->getAlign());
    auto *Y = B.CreateAlignedLoad(
        I64, B.CreateInBoundsPtrAdd(Cursor, B.getInt64(8)), Len->getAlign());
    auto *NextCursor = B.CreateInBoundsPtrAdd(Cursor, B.getInt64(16));
    Cursor->addIncoming(NextCursor, Latch);
    auto *ReadLoop = cast<CondBrInst>(H->getTerminator())->getSuccessor(1);
    auto *Finish = cast<CondBrInst>(ReadLoop->getTerminator())->getSuccessor(0);
    auto outside = [&](llvm::Use &U) {
      auto *BB = cast<Instruction>(U.getUser())->getParent();
      return BB != H && BB != Join && BB != ReadLoop && BB != Finish;
    };
    Index->replaceUsesWithIf(Key, outside);
    Ptr->replaceUsesWithIf(X, outside);
    Len->replaceUsesWithIf(Y, outside);
    Distinct->replaceUsesWithIf(D, outside);
    D->addIncoming(Distinct, Join);
    D->addIncoming(DNext, Latch);
    P->addIncoming(Next, Join);
    Distinct->addIncoming(Distinct, Join);
    B.SetInsertPoint(Join->getTerminator());
    // A single frozen masked result must select the same row for the
    // vacancy check and for its subsequent stores.
    Value *StableIndex =
        B.CreateAnd(B.CreateFreeze(Index), B.getInt64(Capacity - 1));
    B.CreateStore(StableIndex, B.CreateInBoundsGEP(I64, Buffer, Fill));
    auto *Addr =
        B.CreateInBoundsGEP(Slot->getSourceElementType(), Base, StableIndex);
    B.CreateIntrinsic(Intrinsic::prefetch, {Addr->getType()},
                      {Addr, B.getInt32(0), B.getInt32(3), B.getInt32(1)});
    auto *N = B.CreateAdd(Fill, B.getInt64(1));
    Fill->addIncoming(N, Join);
    // A full table may loop forever. In scalar mode only the original
    // latch observes the end pointer, after the probe has succeeded.
    auto *CanContinue = B.CreateAnd(
        Disjoint,
        B.CreateAnd(B.CreateICmpULT(N, B.getInt64(Width)),
                    B.CreateICmpULE(Distinct, B.getInt64(Capacity - Width))));
    auto *Flush =
        B.CreateSelect(CanContinue, B.CreateICmpEQ(Next, End), B.getTrue());
    B.CreateCondBr(Flush, Consume, H);
    Join->getTerminator()->eraseFromParent();
    B.SetInsertPoint(Latch->getTerminator());
    auto *After = B.CreateAdd(Use, B.getInt64(1));
    Use->addIncoming(After, Latch);
    B.CreateCondBr(B.CreateICmpEQ(After, N), Tail, Consume);
    Latch->getTerminator()->eraseFromParent();
  }
};
struct BatchTableLookups : OptionalPassInfoMixin<BatchTableLookups> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &AM) {
    if (F.hasFnAttribute(Attribute::NullPointerIsValid) || F.hasOptNone() ||
        F.hasOptSize() || F.hasGC() || F.hasFnAttribute(Attribute::Naked) ||
        F.isPresplitCoroutine() ||
        F.getParent()->getTargetTriple().getArch() != Triple::x86_64)
      return PreservedAnalyses::all();
    for (Attribute A : F.getAttributes().getFnAttrs())
      if (A.isEnumAttribute() &&
          Attribute::getNameFromAttrKind(A.getKindAsEnum())
              .starts_with("sanitize_"))
        return PreservedAnalyses::all();
    if (F.getInstructionCount() > 4096 ||
        F.hasFnAttribute(Attribute::ReturnsTwice) ||
        F.hasFnAttribute(Attribute::StrictFP) ||
        F.hasFnAttribute(Attribute::NoDuplicate))
      return PreservedAnalyses::all();
    for (auto &I : instructions(F))
      if (auto *C = dyn_cast<CallBase>(&I))
        if (C->hasFnAttr(Attribute::ReturnsTwice) ||
            C->getIntrinsicID() == Intrinsic::eh_sjlj_setjmp)
          return PreservedAnalyses::all();
    for (auto *L : AM.getResult<LoopAnalysis>(F)) {
      Distribution D(*L);
      if (D.matchNest() && D.legal(AM.getResult<AAManager>(F),
                                   AM.getResult<TargetLibraryAnalysis>(F))) {
        D.distribute();
        return PreservedAnalyses::none();
      }
    }
    return PreservedAnalyses::all();
  }
};
} // namespace table_lookups
} // namespace
