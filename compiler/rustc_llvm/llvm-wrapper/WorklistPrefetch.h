// Prefetch through a private, contiguous worklist of 32-bit indices.
// Track the original allocation separately from the mutable owner. Only a
// proven initialized prefix can supply predictions. An opaque use of either
// the owner or the data permanently invalidates that proof.
#pragma once

#include "llvm/Analysis/CFG.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/SimplifyQuery.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/PassManager.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#include "llvm/Transforms/Utils/PromoteMemToReg.h"

namespace {
namespace worklist_prefetch {
using namespace llvm;

// Only predict traversals of large word tables with a concrete extent.
uint64_t words(CallInst *A, Instruction *At, DominatorTree &DT) {
  if (!A || !A->getType()->isPointerTy() ||
      A->getType()->getPointerAddressSpace() || !A->getCalledFunction() ||
      !A->hasRetAttr(Attribute::NoAlias) ||
      (A->getCalledFunction()->getAttributes().getAllocKind() &
       AllocFnKind::Alloc) == AllocFnKind::Unknown ||
      !isGuaranteedNotToBeUndefOrPoison(A) || !DT.dominates(A, At) ||
      !isKnownNonZero(
          A, SimplifyQuery(A->getModule()->getDataLayout(), &DT, nullptr, At)))
    return 0;
  auto Bytes = A->getRetDereferenceableOrNullBytes();
  return Bytes > INT64_MAX || Bytes < 262144 ? 0 : Bytes / 4;
}

// LoopInfo misses irreducible cycles. An initialization must not run again
// after an opaque call, even on a path through such a cycle.
bool canRepeat(BasicBlock *BB) {
  SmallVector<BasicBlock *, 8> Todo{BB};
  SmallPtrSet<BasicBlock *, 32> Seen;
  while (!Todo.empty()) {
    auto *B = Todo.pop_back_val();
    if (!Seen.insert(B).second)
      continue;
    if (Seen.size() > 128)
      return true;
    for (auto *Pred : predecessors(B)) {
      if (Pred == BB)
        return true;
      Todo.push_back(Pred);
    }
  }
  return false;
}

bool wordAccess(GetElementPtrInst *G) {
  auto *T = dyn_cast<ArrayType>(G->getSourceElementType());
  return T && T->getNumElements() == 4 && T->getElementType()->isIntegerTy(8) &&
         G->getType()->isPointerTy() && G->getNumIndices() == 1 &&
         G->isInBounds() && G->hasNoUnsignedWrap() &&
         G->getOperand(1)->getType()->isIntegerTy(64);
}

// In addition to known defined leaves, accept recurrences using only phi
// nodes and wrapping integer addition. For a zeroed table this also proves
// by induction that writes of this form keep its contents initialized.
bool defined(Value *V, CallInst *Zeroed = nullptr) {
  SmallVector<Value *, 16> Todo{V};
  SmallPtrSet<Value *, 32> Seen;
  while (!Todo.empty()) {
    V = Todo.pop_back_val();
    if (!Seen.insert(V).second)
      continue;
    if (Seen.size() > 64)
      return false;
    if (isGuaranteedNotToBeUndefOrPoison(V))
      continue;
    if (auto *P = dyn_cast<PHINode>(V)) {
      if (P->getNumIncomingValues() > 64)
        return false;
      for (Value *In : P->incoming_values())
        Todo.push_back(In);
    } else if (auto *L = dyn_cast<LoadInst>(V)) {
      if (!Zeroed || L->hasPoisonGeneratingMetadata() ||
          L->getPointerOperand() != Zeroed || !L->isSimple() ||
          !L->getType()->isIntegerTy(32))
        return false;
    } else if (auto *I = dyn_cast<BinaryOperator>(V)) {
      if (I->getOpcode() != Instruction::Add || I->hasPoisonGeneratingFlags())
        return false;
      Todo.push_back(I->getOperand(0));
      Todo.push_back(I->getOperand(1));
    } else {
      return false;
    }
  }
  return true;
}

bool nullTest(Instruction *I) {
  auto *C = dyn_cast<ICmpInst>(I);
  return C && C->isEquality() && isa<ConstantPointerNull>(C->getOperand(1));
}

// The offset table is read ahead. Require a zeroed, private object and
// reject any operation that could invalidate or expose its storage.
bool privateTable(CallInst *A, Instruction *At, DominatorTree &DT,
                  LoopInfo &LI) {
  if (!words(A, At, DT) ||
      (A->getCalledFunction()->getAttributes().getAllocKind() &
       AllocFnKind::Zeroed) == AllocFnKind::Unknown)
    return false;
  SmallVector<Value *, 16> Todo{A};
  unsigned N = 0;
  while (!Todo.empty()) {
    auto *V = Todo.pop_back_val();
    for (User *Use : V->users()) {
      auto *I = dyn_cast<Instruction>(Use);
      if (!I || ++N > 192)
        return false;
      if (nullTest(I))
        continue;
      if (auto *G = dyn_cast<GetElementPtrInst>(I)) {
        if (G->getPointerOperand() != V || !G->getType()->isPointerTy() ||
            !G->isInBounds())
          return false;
        Todo.push_back(G);
      } else if (auto *S = dyn_cast<StoreInst>(I)) {
        if (S->getPointerOperand() != V || !S->isSimple() ||
            !S->getValueOperand()->getType()->isIntegerTy(32) ||
            !defined(S->getValueOperand(), A))
          return false;
      } else if (auto *L = dyn_cast<LoadInst>(I)) {
        if (!L->isSimple() || !L->getType()->isIntegerTy(32))
          return false;
      } else if (auto *C = dyn_cast<MemCpyInst>(I)) {
        if (C->hasOperandBundles() || C->isVolatile() ||
            C->getRawSource() != V || C->getRawDest() == V)
          return false;
      } else if (auto *C = dyn_cast<CallBase>(I)) {
        if (!C->getCalledFunction() ||
            (C->getCalledFunction()->getAttributes().getAllocKind() &
             AllocFnKind::Free) == AllocFnKind::Unknown ||
            isPotentiallyReachable(C, At, nullptr, &DT, &LI))
          return false;
      } else {
        return false;
      }
    }
  }
  return true;
}

struct Site {
  Instruction *At;
  PHINode *Cursor;
  SmallVector<CallInst *, 2> Tables;
  CallInst *Offsets = nullptr;
  CallInst *Payload = nullptr;
};

struct Queue {
  StoreInst *Init;
  CallInst *Root;
  uint64_t Count;
  DominatorTree &DT;
  LoopInfo &LI;
  SmallVector<Value *, 16> Bases;
  SmallVector<Instruction *, 16> Stops;
  SmallVector<std::pair<StoreInst *, Value *>, 16> Writes;
  SmallVector<Site, 4> Sites;

  Queue(StoreInst *S, DominatorTree &D, LoopInfo &L)
      : Init(S), Root(dyn_cast<CallInst>(S->getValueOperand())),
        Count(words(Root, S, D)), DT(D), LI(L) {}

  // There must be a single initialization of the private owner slot. An
  // opaque use (including growth or free) permanently disables lookahead.
  bool owner() {
    auto *Slot = dyn_cast<GetElementPtrInst>(Init->getPointerOperand());
    if (!Slot || !Init->isSimple() || !Count ||
        LI.getLoopFor(Root->getParent()) || LI.getLoopFor(Init->getParent()) ||
        !Slot->getType()->isPointerTy() || canRepeat(Init->getParent()) ||
        canRepeat(Root->getParent()))
      return false;
    auto *Box = dyn_cast<AllocaInst>(Slot->getPointerOperand());
    const auto &DL = Init->getModule()->getDataLayout();
    APInt Off(64, 0);
    if (!Box || !Box->isStaticAlloca() || Box->isSwiftError() ||
        Box->getAddressSpace() || !Slot->accumulateConstantOffset(DL, Off) ||
        Off.ugt(4096))
      return false;
    auto Offset = Off.getZExtValue();
    SmallVector<std::pair<Value *, uint64_t>, 8> Fields{{Box, 0}};
    for (unsigned i = 0; i < Fields.size(); ++i) {
      auto [V, Pos] = Fields[i];
      for (User *U : V->users()) {
        auto *I = dyn_cast<Instruction>(U);
        if (!I)
          return false;
        if (I == Init)
          continue;
        if (auto *G = dyn_cast<GetElementPtrInst>(I)) {
          APInt O(64, 0);
          if (V != Box || !G->accumulateConstantOffset(DL, O) || O.ugt(4096) ||
              !G->isInBounds() || !G->hasNoUnsignedWrap() ||
              !G->getType()->isPointerTy())
            return false;
          Fields.emplace_back(G, O.getZExtValue());
        } else if (auto *S = dyn_cast<StoreInst>(I)) {
          if (!S->isSimple() || S->getPointerOperand() != V ||
              !S->getValueOperand()->getType()->isIntegerTy(64) ||
              !(Pos + 8 <= Offset || Pos >= Offset + 8))
            return false;
        } else if (auto *L = dyn_cast<LoadInst>(I)) {
          if (!L->isSimple())
            return false;
          if (L->getType()->isPointerTy()) {
            if (V != Slot || L->getType() != Root->getType() ||
                !DT.dominates(Init, L))
              return false;
            Bases.push_back(L);
          } else if (!L->getType()->isIntegerTy(64) ||
                     !(Pos + 8 <= Offset || Pos >= Offset + 8))
            return false;
        } else if (auto *C = dyn_cast<CallBase>(I)) {
          if (C->getIntrinsicID() == Intrinsic::lifetime_start &&
              !C->hasOperandBundles() && V == Box && DT.dominates(C, Init))
            continue;
          if (!DT.dominates(Init, C))
            return false;
          Stops.push_back(C);
        } else {
          return false;
        }
      }
    }
    return true;
  }

  void findPayload(Site &S, CallInst *A, LoadInst *Read) {
    for (User *R : Read->users()) {
      auto *Cast = dyn_cast<CastInst>(R);
      if (!Cast || !isa<SExtInst, ZExtInst>(Cast))
        continue;
      for (User *J : Cast->users()) {
        auto *IV = dyn_cast<PHINode>(J);
        if (!IV)
          continue;
        for (User *K : IV->users()) {
          auto *Addr = dyn_cast<GetElementPtrInst>(K);
          if (!Addr || !wordAccess(Addr) || Addr->getOperand(1) != IV)
            continue;
          auto *Payload = dyn_cast<CallInst>(Addr->getPointerOperand());
          if (Payload && privateTable(Payload, S.At, DT, LI) &&
              privateTable(A, S.At, DT, LI)) {
            S.Offsets = A;
            S.Payload = Payload;
            return;
          }
        }
      }
    }
  }

  void findSite(LoadInst *L, PHINode *Cursor) {
    if (!Cursor || Cursor->getParent() != L->getParent())
      return;
    auto *Loop = LI.getLoopFor(Cursor->getParent());
    if (!Loop || Loop->getHeader() != Cursor->getParent() ||
        !Loop->getLoopLatch() || !Loop->getLoopPredecessor() ||
        Cursor->getNumIncomingValues() != 2)
      return;
    auto *Inc = dyn_cast<BinaryOperator>(
        Cursor->getIncomingValueForBlock(Loop->getLoopLatch()));
    if (!Inc || Inc->getOpcode() != Instruction::Add ||
        Inc->getOperand(0) != Cursor || !isa<ConstantInt>(Inc->getOperand(1)) ||
        !cast<ConstantInt>(Inc->getOperand(1))->isOne())
      return;
    for (User *U : L->users()) {
      auto *Ext = dyn_cast<CastInst>(U);
      if (!Ext || !isa<SExtInst, ZExtInst>(Ext))
        continue;
      for (User *X : Ext->users()) {
        auto *G = dyn_cast<GetElementPtrInst>(X);
        if (!G || !wordAccess(G) || G->getOperand(1) != Ext)
          continue;
        auto *A = dyn_cast<CallInst>(G->getPointerOperand());
        auto *Read = dyn_cast_or_null<LoadInst>(G->getNextNode());
        if (!Read || !Read->isSimple() || Read->getPointerOperand() != G ||
            !Read->getType()->isIntegerTy(32) || !words(A, G, DT))
          continue;
        auto *At = G->getParent()->getTerminator();
        if (!isa<CondBrInst, UncondBrInst>(At) || !DT.dominates(L, At) ||
            !DT.dominates(Init, At) || At->getParent()->hasAddressTaken() ||
            At->getParent()->isEHPad() ||
            llvm::any_of(*At->getParent(),
                         [](Instruction &K) { return isa<CallBase>(K); }))
          continue;
        Site *Entry = nullptr;
        for (auto &E : Sites)
          if (E.At == At && E.Cursor == Cursor)
            Entry = &E;
        if (!Entry) {
          Sites.push_back({At, Cursor, {}});
          Entry = &Sites.back();
        }
        if (!is_contained(Entry->Tables, A))
          Entry->Tables.push_back(A);
        findPayload(*Entry, A, Read);
      }
    }
  }

  bool leaf(Instruction *I, Value *Ptr, Value *Index) {
    if (auto *S = dyn_cast_or_null<StoreInst>(I)) {
      if (!S->isSimple() || S->getPointerOperand() != Ptr ||
          !S->getValueOperand()->getType()->isIntegerTy(32) ||
          !DT.dominates(Init, S) || !defined(Index) ||
          !defined(S->getValueOperand()))
        return false;
      Writes.emplace_back(S, Index);
      return true;
    }
    auto *L = dyn_cast_or_null<LoadInst>(I);
    if (!L || !L->isSimple() || !L->getType()->isIntegerTy(32) ||
        !DT.dominates(Init, L))
      return false;
    findSite(L, dyn_cast<PHINode>(Index));
    return true;
  }

  bool scan() {
    if (!owner())
      return false;
    auto *Zero = ConstantInt::get(Type::getInt64Ty(Init->getContext()), 0);
    SmallPtrSet<Value *, 32> Flow;
    Bases.push_back(Root);
    while (!Bases.empty()) {
      auto *V = Bases.pop_back_val();
      if (!Flow.insert(V).second)
        continue;
      if (Flow.size() > 128)
        return false;
      for (User *U : V->users()) {
        auto *I = dyn_cast<Instruction>(U);
        if (!I)
          return false;
        if (I == Init || nullTest(I))
          continue;
        if (isa<PHINode>(I)) {
          Bases.push_back(I);
        } else if (auto *G = dyn_cast<GetElementPtrInst>(I)) {
          if (!wordAccess(G) || G->getPointerOperand() != V)
            return false;
          for (User *Use : G->users())
            if (!leaf(dyn_cast<Instruction>(Use), G, G->getOperand(1)))
              return false;
        } else if (isa<CallBase>(I)) {
          if (!DT.dominates(Init, I))
            return false;
          Stops.push_back(I);
        } else if (!leaf(I, V, Zero))
          return false;
      }
    }
    for (auto *V : Flow)
      if (auto *P = dyn_cast<PHINode>(V))
        for (Value *X : P->incoming_values())
          if (!Flow.contains(X))
            return false;
    return !Sites.empty() && !Writes.empty() && Writes.size() <= 64 &&
           Sites.size() <= 16 && llvm::all_of(Sites, [](const Site &S) {
             return S.Tables.size() <= 4;
           });
  }

  void install() {
    // Separate the two stages to overlap the first table access with
    // unrelated work before it supplies an offset to the second.
    constexpr uint64_t Far = 12, Near = 4;
    auto &F = *Init->getFunction();
    IRBuilder<> B(&*F.getEntryBlock().getFirstInsertionPt());
    auto *Prefix = B.CreateAlloca(B.getInt64Ty());
    auto *Cap = B.getInt64(Count);
    auto *Invalid = B.getInt64(UINT64_MAX);
    B.SetInsertPoint(Init);
    B.CreateStore(B.getInt64(0), Prefix);
    for (auto *I : Stops) {
      B.SetInsertPoint(I);
      B.CreateStore(Invalid, Prefix);
    }

    // Only a store directly at the end of the initialized prefix extends
    // it. An escaped queue cannot be reactivated, even by a write at zero.
    for (auto [S, Idx] : Writes) {
      B.SetInsertPoint(S->getNextNode());
      auto *Old = B.CreateLoad(B.getInt64Ty(), Prefix);
      auto *Valid = B.CreateICmpULT(Old, Cap);
      auto *Inc = B.CreateAnd(Valid, B.CreateICmpEQ(Idx, Old));
      Value *N = B.CreateAdd(Old, B.CreateZExt(Inc, B.getInt64Ty()));
      if (isa<ConstantInt>(Idx) && cast<ConstantInt>(Idx)->isZero())
        N = B.CreateSelect(B.CreateICmpULE(Old, Cap), B.getInt64(1), Old);
      B.CreateStore(N, Prefix);
    }

    for (auto &S : Sites) {
      B.SetInsertPoint(S.At);
      auto *End = B.CreateLoad(B.getInt64Ty(), Prefix);
      auto *Future = B.CreateAdd(B.CreateFreeze(S.Cursor), B.getInt64(Far));
      auto *Valid =
          B.CreateAnd(B.CreateICmpULT(Future, End), B.CreateICmpULE(End, Cap));
      B.SetInsertPoint(SplitBlockAndInsertIfThen(Valid, S.At, false));
      auto load = [&](Value *Ptr) {
        return B.CreateZExt(
            B.CreateFreeze(B.CreateAlignedLoad(B.getInt32Ty(), Ptr, Align(1))),
            B.getInt64Ty());
      };
      auto address = [&](CallInst *A, Value *Index) {
        auto *Bound = B.getInt64(A->getRetDereferenceableOrNullBytes() / 4);
        auto *J =
            B.CreateSelect(B.CreateICmpULT(Index, Bound), Index, B.getInt64(0));
        return B.CreateGEP(B.getInt32Ty(), A, J);
      };
      auto hint = [&](Value *P) {
        B.CreateIntrinsic(Intrinsic::prefetch, {P->getType()},
                          {P, B.getInt32(0), B.getInt32(3), B.getInt32(1)});
      };
      auto *Item = load(B.CreateGEP(B.getInt32Ty(), Root, Future));
      for (auto *Table : S.Tables)
        hint(address(Table, Item));

      // If an offset table itself selects a payload, issue a second hint
      // closer to use. The closer index is always <= the guarded index.
      if (S.Payload) {
        auto *Gap = B.getInt64(Far - Near);
        auto *Closer = B.CreateSelect(B.CreateICmpUGE(Future, Gap),
                                      B.CreateSub(Future, Gap), B.getInt64(0));
        auto *Row = load(B.CreateGEP(B.getInt32Ty(), Root, Closer));
        hint(address(S.Payload, load(address(S.Offsets, Row))));
      }
    }
    DT.recalculate(F);
    PromoteMemToReg({Prefix}, DT);
  }
};

struct WorklistPrefetch : OptionalPassInfoMixin<WorklistPrefetch> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &AM) {
    const auto &DL = F.getDataLayout();
    if (DL.getTypeAllocSize(Type::getInt32Ty(F.getContext())) != 4 ||
        DL.getTypeAllocSize(
            ArrayType::get(Type::getInt8Ty(F.getContext()), 4)) != 4 ||
        DL.getTypeAllocSize(Type::getInt8Ty(F.getContext())) != 1 ||
        F.hasFnAttribute(Attribute::ReturnsTwice) || F.hasOptNone() ||
        F.hasOptSize() || F.hasGC() || F.isPresplitCoroutine() ||
        F.hasFnAttribute(Attribute::Naked) ||
        F.hasFnAttribute(Attribute::NoDuplicate) ||
        F.hasFnAttribute(Attribute::NoMerge) ||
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
    // Nonlocal re-entry could bypass invalidation of the prefix after a
    // growth call. Reject such control flow and opaque assembly.
    SmallVector<StoreInst *, 4> Owners;
    for (auto &I : instructions(F)) {
      if (isa<CatchPadInst, CleanupPadInst, CatchSwitchInst>(I))
        return PreservedAnalyses::all();
      if (auto *C = dyn_cast<CallBase>(&I);
          C && (C->hasFnAttr(Attribute::ReturnsTwice) ||
                C->getIntrinsicID() == Intrinsic::eh_sjlj_setjmp ||
                C->isInlineAsm() || isa<CallBrInst>(C) || C->isConvergent()))
        return PreservedAnalyses::all();
      if (auto *S = dyn_cast<StoreInst>(&I);
          S && isa<CallInst>(S->getValueOperand()) &&
          S->getValueOperand()->getType()->isPointerTy() &&
          isa<GetElementPtrInst>(S->getPointerOperand()))
        Owners.push_back(S);
    }
    if (Owners.empty() || Owners.size() > 16)
      return PreservedAnalyses::all();
    auto &DT = AM.getResult<DominatorTreeAnalysis>(F);
    auto &LI = AM.getResult<LoopAnalysis>(F);
    for (auto *S : Owners) {
      Queue Q(S, DT, LI);
      if (Q.scan()) {
        Q.install();
        return PreservedAnalyses::none();
      }
    }
    return PreservedAnalyses::all();
  }
};
} // namespace worklist_prefetch
} // namespace
