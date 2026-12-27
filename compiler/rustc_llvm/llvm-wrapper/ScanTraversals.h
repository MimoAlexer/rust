// Merge repeated wrapping reductions over the same read-only roots.
// The traversal keeps the original scalar control flow and checks while
// BatchTraversals handles independent integer work for each pass number.
#pragma once

#include "BatchTraversals.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/IR/Dominators.h"
#include "llvm/Transforms/Utils/LoopUtils.h"

namespace {
namespace traversals {
using namespace llvm;

struct Scan {
  Loop &Outer;
  unsigned Term = 0;
  SmallPtrSet<Value *, 32> Varying;
  Loop *Inner;
  ConstantInt *Count;
  ICmpInst *Cmp;
  PHINode *Index;
  BinaryOperator *Inc, *Sum;
  InvokeInst *Call = nullptr;
  SmallPtrSet<Value *, 32> Lane;

  explicit Scan(Loop &L) : Outer(L) {}

  // Match a small, fixed number of read-only traversals. The only state
  // carried across complete scans is a wrapping integer sum and the index.
  bool match(bool MarkOnly = false) {
    auto *Caller = Outer.getHeader()->getParent();
    const auto &Target = Caller->getParent()->getTargetTriple();
    const auto &DL = Caller->getDataLayout();
    if (Outer.getParentLoop() || Outer.getSubLoops().size() != 1 ||
        Caller->hasOptNone() || Caller->hasOptSize() ||
        Target.getArch() != Triple::x86_64 || !Target.isOSLinux() ||
        DL.isNonIntegralAddressSpace(0) || DL.hasUnstableRepresentation(0U) ||
        DL.hasExternalState(0U))
      return false;
    Inner = Outer.getSubLoops().front();
    auto *H = Outer.getHeader(), *T = Outer.getLoopLatch(),
         *Pre = Outer.getLoopPredecessor();
    auto *I = Inner->getHeader(), *L = Inner->getLoopLatch();
    if (!T || !Pre || !L || !Inner->isInnermost() ||
        Outer.getNumBlocks() != Inner->getNumBlocks() + 2 ||
        Inner->getLoopPreheader() != H || T->getSinglePredecessor() != L ||
        !isa<UncondBrInst>(H->getTerminator()) ||
        !isa<CondBrInst>(L->getTerminator()) || H->size() != 4 ||
        Outer.getNumBlocks() > 24 ||
        std::distance(H->phis().begin(), H->phis().end()) != 2)
      return false;
    auto *Br = dyn_cast<CondBrInst>(T->getTerminator());
    Cmp = Br ? dyn_cast<ICmpInst>(Br->getCondition()) : nullptr;
    if (!Cmp || !Cmp->isEquality() || !Cmp->hasOneUse() ||
        Cmp->getParent() != T ||
        Br->getSuccessor(Cmp->getPredicate() == ICmpInst::ICMP_EQ) != H)
      return false;
    Count = dyn_cast<ConstantInt>(Cmp->getOperand(1));
    Inc = dyn_cast<BinaryOperator>(Cmp->getOperand(0));
    if (!Count || !Count->getType()->isIntegerTy(64) ||
        Count->getLimitedValue() < 2 || Count->getLimitedValue() > 8 || !Inc ||
        Inc->getParent() != H || Inc->getOpcode() != Instruction::Add ||
        !Inc->hasNUses(2) || !matchOne(Inc->getOperand(1)))
      return false;
    Index = dyn_cast<PHINode>(Inc->getOperand(0));
    if (!Index || Index->getParent() != H ||
        Index->getNumIncomingValues() != 2 ||
        Index->getIncomingValueForBlock(T) != Inc ||
        !matchZero(Index->getIncomingValueForBlock(Pre)))
      return false;
    auto *Acc = cast<PHINode>(&H->front());
    if (Acc == Index)
      Acc = cast<PHINode>(Acc->getNextNode());
    if (!Acc->getType()->isIntegerTy(64) || !Acc->hasOneUse())
      return false;
    auto *Part = dyn_cast<PHINode>(*Acc->user_begin());
    if (!Part || Part->getParent() != I || !Part->hasOneUse() ||
        Part->getNumIncomingValues() != 2 ||
        Part->getIncomingValueForBlock(H) != Acc)
      return false;
    Sum = dyn_cast<BinaryOperator>(Part->getIncomingValueForBlock(L));
    if (!Sum || Sum->getOpcode() != Instruction::Add || Sum->getParent() != L ||
        Sum->hasPoisonGeneratingFlags() || *Part->user_begin() != Sum)
      return false;
    Term = Sum->getOperand(0) == Part ? 1 : 0;
    Value *Last = Acc->getIncomingValueForBlock(T);
    if (auto *P = dyn_cast<PHINode>(Last);
        P && P->getParent() == T && P->getNumIncomingValues() == 1) {
      if (P->getIncomingValue(0) != Sum || !Sum->hasNUses(2) ||
          !P->hasNUses(2) || T->size() != 3)
        return false;
    } else if (Last != Sum || !Sum->hasNUses(3) || T->size() != 2)
      return false;
    auto *Exit = Br->getSuccessor(Cmp->getPredicate() != ICmpInst::ICMP_EQ);
    bool Result = false;
    for (User *U : Last->users()) {
      if (U == Part || U == Acc)
        continue;
      auto *P = dyn_cast<PHINode>(U);
      if (!P || P->getParent() != Exit ||
          P->getIncomingValueForBlock(T) != Last)
        return false;
      Result = true;
    }
    if (!Result || Outer.contains(Exit))
      return false;

    // Keep side exits, including bounds-check failures, on the first scan.
    // No instruction may write or synchronize between traversals.
    for (BasicBlock *BB : Outer.blocks()) {
      if (BB->hasAddressTaken() || BB->isEHPad())
        return false;
      for (Instruction &V : *BB) {
        for (auto *Operand : V.operand_values())
          if (Operand->getType()->isPointerTy() &&
              Operand->getType()->getPointerAddressSpace() != 0)
            return false;
        if (auto *Read = dyn_cast<LoadInst>(&V)) {
          if (!Read->isSimple() || Read->getPointerAddressSpace() ||
              !(V.getType()->isIntegerTy() || V.getType()->isPointerTy()))
            return false;
        } else if (auto *C = dyn_cast<InvokeInst>(&V)) {
          if (Call || !C->hasOneUse() || !C->getNormalDest()->phis().empty() ||
              C->arg_empty() || C->getArgOperand(C->arg_size() - 1) != Index ||
              C->getNormalDest()->getSinglePredecessor() != BB ||
              !Inner->contains(C->getNormalDest()) ||
              Inner->contains(C->getUnwindDest()) || !C->getCalledFunction() ||
              !C->getCalledFunction()->hasLocalLinkage() ||
              C->getCalledFunction()->doesNotRecurse() ||
              C->getCallingConv() != CallingConv::Fast ||
              !C->getType()->isIntegerTy(64) || (!MarkOnly && !eligible(C)))
            return false;
          for (unsigned J = 0; J < C->arg_size(); J++)
            if (!C->paramHasAttr(J, Attribute::NoUndef))
              return false;
          Call = C;
        } else if (auto *C = dyn_cast<CallInst>(&V)) {
          if (C->hasOperandBundles() ||
              C->getIntrinsicID() != Intrinsic::experimental_noalias_scope_decl)
            return false;
        } else if (auto *Op = dyn_cast<BinaryOperator>(&V)) {
          if (!Op->getType()->isIntegerTy() ||
              !isSafeToSpeculativelyExecute(Op))
            return false;
        } else if (!isa<ZExtInst, SExtInst, TruncInst, PHINode, ICmpInst,
                        GetElementPtrInst, SelectInst, CondBrInst, UncondBrInst,
                        SwitchInst>(V))
          return false;
      }
    }
    if (!Call)
      return false;
    // No address, control decision, other invoke argument or side exit
    // may depend on the pass number or the return value.
    SmallVector<Value *> Work{Index, Call};
    Lane.insert(Index);
    Lane.insert(Call);
    bool Found = false;
    while (!Work.empty()) {
      Value *V = Work.pop_back_val();
      for (Use &U : V->uses()) {
        auto *Op = dyn_cast<Instruction>(U.getUser());
        if (V == Index &&
            (Op == Inc || (Op == Call && Call->isArgOperand(&U) &&
                           Call->getArgOperandNo(&U) == Call->arg_size() - 1)))
          continue;
        if (Op == Sum) {
          if (U.getOperandNo() != Term)
            return false;
          Found = true;
          continue;
        }
        if (Lane.size() > 32 || !Op || !Inner->contains(Op) ||
            !Op->getType()->isIntegerTy(64) || !Op->hasOneUse())
          return false;
        if (auto *P = dyn_cast<PHINode>(Op)) {
          if (P->getParent() != L || P != Sum->getOperand(Term))
            return false;
          SmallPtrSet<BasicBlock *, 4> Unique;
          for (auto *Pred : P->blocks())
            if (!Unique.insert(Pred).second)
              return false;
        } else {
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
        if (Lane.insert(Op).second)
          Work.push_back(Op);
      }
    }
    auto *F = Call->getCalledFunction();
    // Inspect the callee body only at module scope.
    return Found &&
           (MarkOnly || legal(*F, F->getArg(F->arg_size() - 1), Varying));
  }
  static bool matchZero(Value *V) {
    auto *C = dyn_cast<ConstantInt>(V);
    return C && C->isZero();
  }
  static bool matchOne(Value *V) {
    auto *C = dyn_cast<ConstantInt>(V);
    return C && C->isOne();
  }

  bool combine() {
    Function *F = Call->getCalledFunction();
    unsigned Last = F->arg_size() - 1;

    unsigned N = Count->getZExtValue();
    SmallVector<Constant *, 8> Values;
    for (unsigned K = 0; K < N; K++)
      Values.push_back(ConstantInt::get(Count->getType(), K));
    Function *G = specialize(*F, F->getArg(Last), Values, Varying);
    if (!G)
      return false;
    IRBuilder<> B(Call);
    SmallVector<Value *> Args(Call->args());
    Args.back() = Values.front();
    auto *R =
        B.CreateInvoke(G, Call->getNormalDest(), Call->getUnwindDest(), Args);
    R->setCallingConv(F->getCallingConv());
    // A term is either invariant, or a single-use tree of lane-local
    // integer operations. Construct PHI inputs on their original edges.
    auto widen = [&](auto &Self, Value *V, IRBuilder<> &B) -> Value * {
      if (V == Index)
        return ConstantVector::get(Values);
      if (V == Call)
        return R;
      if (!Lane.contains(V))
        return B.CreateVectorSplat(N, V);
      if (auto *P = dyn_cast<PHINode>(V)) {
        auto *Q = PHINode::Create(R->getType(), P->getNumIncomingValues(),
                                  "scan", P->getIterator());
        for (unsigned J = 0; J < P->getNumIncomingValues(); J++) {
          auto *Pred = P->getIncomingBlock(J);
          IRBuilder<> IB(Pred->getTerminator());
          Q->addIncoming(Self(Self, P->getIncomingValue(J), IB), Pred);
        }
        return Q;
      }
      auto *Op = cast<BinaryOperator>(V);
      auto *A = Self(Self, Op->getOperand(0), B);
      auto *D = Self(Self, Op->getOperand(1), B);
      return B.CreateBinOp(Op->getOpcode(), A, D);
    };
    B.SetInsertPoint(Sum);
    // Wrapping addition is associative. One scalar scan now accumulates
    // all lanes. The first throwing traversal still unwinds along its edge.
    Sum->setOperand(Term,
                    B.CreateAddReduce(widen(widen, Sum->getOperand(Term), B)));
    Cmp->setOperand(1, ConstantInt::get(Count->getType(), 1));
    for (auto *V : Lane)
      if (V != Index)
        cast<Instruction>(V)->dropAllReferences();
    for (auto *V : Lane)
      if (V != Index)
        cast<Instruction>(V)->eraseFromParent();

    return true;
  }
};

// The function simplifier can fully unroll the outer loop before the
// module pass is allowed to create the vector-returning helper.
struct PreserveScan : OptionalPassInfoMixin<PreserveScan> {
  PreservedAnalyses run(Loop &L, LoopAnalysisManager &,
                        LoopStandardAnalysisResults &, LPMUpdater &) {
    if (!L.getLoopID() && Scan(L).match(/*MarkOnly=*/true)) {
      auto &C = L.getHeader()->getContext();
      L.setLoopID(makePostTransformationMetadata(
          C, nullptr, {},
          {MDNode::get(C, MDString::get(C, "llvm.loop.unroll.disable"))}));
    }
    return PreservedAnalyses::all();
  }
};
struct ScanTraversals : PassInfoMixin<ScanTraversals> {
  PreservedAnalyses run(Module &M, ModuleAnalysisManager &) {
    if (M.getTargetTriple().getArch() != Triple::x86_64 ||
        !M.getTargetTriple().isOSLinux())
      return PreservedAnalyses::all();
    bool Changed = false;
    for (auto &F : M) {
      if (F.isDeclaration() || F.hasOptNone() || F.hasOptSize())
        continue;
      if (!llvm::any_of(F, [](BasicBlock &BB) {
            auto *C = dyn_cast<InvokeInst>(BB.getTerminator());
            return C && !C->arg_empty() &&
                   isa<PHINode>(C->getArgOperand(C->arg_size() - 1));
          }))
        continue;
      DominatorTree DT(F);
      LoopInfo LI(DT);
      for (auto *L : LI) {
        Scan S{*L};
        if (S.match() && S.combine())
          Changed = true;
      }
    }
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};
} // namespace traversals
} // namespace
