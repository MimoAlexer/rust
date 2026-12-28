// Outline independent rows of a counted, two-buffer loop. Keep the original
// function for all inputs that can reach any early exit.
#pragma once

#include "llvm/Analysis/LoopInfo.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/IntrinsicsX86.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/PatternMatch.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Support/MathExtras.h"
#include "llvm/Support/ModRef.h"
#include "llvm/Transforms/Utils/Cloning.h"

namespace {
namespace row_loops {
using namespace llvm;

struct Counted {
  PHINode *Index;
  ICmpInst *Done;
  uint64_t Begin, End, Step;

  bool match(Loop &L) {
    auto *H = L.getHeader(), *Pre = L.getLoopPredecessor(),
         *Back = L.getLoopLatch();
    if (!Pre || !Back || H->phis().empty() ||
        std::distance(H->phis().begin(), H->phis().end()) != 1)
      return false;
    Index = &*H->phis().begin();
    if (Index->getNumIncomingValues() != 2 ||
        !Index->getType()->isIntegerTy(64))
      return false;
    auto *Initial = dyn_cast<ConstantInt>(Index->getIncomingValueForBlock(Pre));
    auto *Next =
        dyn_cast<BinaryOperator>(Index->getIncomingValueForBlock(Back));
    auto *Br = dyn_cast<CondBrInst>(Back->getTerminator());
    if (!Initial || !Next || Next->getOpcode() != Instruction::Add ||
        Next->getOperand(0) != Index || !Br || Br->getSuccessor(1) != H ||
        L.contains(Br->getSuccessor(0)))
      return false;
    Done = dyn_cast<ICmpInst>(Br->getCondition());
    if (!Done || !Done->hasOneUse() ||
        Done->getPredicate() != ICmpInst::ICMP_EQ ||
        Done->getOperand(0) != Next)
      return false;
    auto *Limit = dyn_cast<ConstantInt>(Done->getOperand(1));
    auto *Amount = dyn_cast<ConstantInt>(Next->getOperand(1));
    if (!Limit || !Amount)
      return false;
    Begin = Initial->getZExtValue();
    End = Limit->getZExtValue();
    Step = Amount->getZExtValue();
    return Step > 0 && Begin < End && End <= INT32_MAX &&
           (End - Begin) % Step == 0;
  }
};

// Address = Stride * row + [Low,High]. Row-relative offsets
// may be negative. Check both endpoints of the scheduled range.
struct Offset {
  int64_t Stride = 0, Low = 0, High = 0;
};
struct Partition {
  Function &F;
  Loop &Outer;
  Counted Rows;
  uint64_t Stride = 0, MinSrc = 0, MinDst = 0;
  SmallVector<Counted, 4> Columns;
  unsigned Writes = 0, Reads = 0;

  Partition(Function &F, Loop &L) : F(F), Outer(L) {}
  bool small(Offset X) {
    return X.Stride >= 0 && X.Stride <= INT32_MAX && X.Low >= -INT32_MAX &&
           X.High <= INT32_MAX;
  }
  bool offset(Value *V, Offset &X, unsigned Depth = 0) {
    if (Depth > 8 || !V->getType()->isIntegerTy(64))
      return false;
    if (V == Rows.Index) {
      X = {1, 0, 0};
      return true;
    }
    if (auto *C = dyn_cast<ConstantInt>(V)) {
      X = {0, C->getSExtValue(), C->getSExtValue()};
      return small(X);
    }
    for (auto &Col : Columns)
      if (V == Col.Index) {
        X = {0, int64_t(Col.Begin), int64_t(Col.End - Col.Step)};
        return true;
      }
    auto *Op = dyn_cast<BinaryOperator>(V);
    if (!Op)
      return false;
    Offset A, B;
    if (!offset(Op->getOperand(0), A, Depth + 1) ||
        !offset(Op->getOperand(1), B, Depth + 1))
      return false;
    if (Op->getOpcode() == Instruction::Shl ||
        Op->getOpcode() == Instruction::Mul) {
      if (B.Stride || B.Low < 0 || B.Low != B.High ||
          (Op->getOpcode() == Instruction::Shl && B.Low > 30))
        return false;
      int64_t K = Op->getOpcode() == Instruction::Shl ? (1LL << B.Low) : B.Low;
      X = {A.Stride * K, A.Low * K, A.High * K};
    } else {
      if (Op->getOpcode() == Instruction::Or) {
        if (!isPowerOf2_64(A.Stride) || A.Low || A.High || B.Stride ||
            B.Low < 0 || B.High >= A.Stride)
          return false;
      } else if (Op->getOpcode() != Instruction::Add)
        return false;
      X = {A.Stride + B.Stride, A.Low + B.Low, A.High + B.High};
    }
    return small(X);
  }

  bool access(Value *P, Type *Ty, bool Write) {
    Offset X;
    while (auto *G = dyn_cast<GetElementPtrInst>(P)) {
      if (!G->getSourceElementType()->isIntegerTy(8) ||
          G->getNumIndices() != 1 || !G->isInBounds() ||
          G->getPointerAddressSpace() != 0 || !G->getType()->isPointerTy())
        return false;
      {
        Offset Add;
        if (!offset(G->getOperand(1), Add))
          return false;
        X = {X.Stride + Add.Stride, X.Low + Add.Low, X.High + Add.High};
        if (!small(X))
          return false;
      }
      P = G->getPointerOperand();
    }
    if (P != F.getArg(Write ? 2 : 0) || !Ty->isIntOrIntVectorTy(8))
      return false;
    auto Bytes = F.getDataLayout().getTypeStoreSize(Ty);
    if (Bytes.isScalable() || !Bytes || Bytes.getFixedValue() > 64 ||
        !X.Stride || X.Stride * int64_t(Rows.Begin) + X.Low < 0)
      return false;
    uint64_t Required = X.Stride * int64_t(Rows.End - 1) + X.High +
                        int64_t(Bytes.getFixedValue());
    if (!Write) {
      MinSrc = std::max(MinSrc, Required);
      ++Reads;
      return true;
    }
    if ((Stride && uint64_t(X.Stride) != Stride) || X.Low < 0 ||
        X.High + int64_t(Bytes.getFixedValue()) > X.Stride)
      return false;
    MinDst = std::max(MinDst, Required);
    Stride = X.Stride;
    ++Writes;
    return true;
  }

  bool guard(CondBrInst *Br) {
    auto *Cmp = dyn_cast<ICmpInst>(Br->getCondition());
    if (!Cmp || !isa<UnreachableInst>(Br->getSuccessor(0)->getTerminator()))
      return false;
    Value *L = Cmp->getOperand(0), *R = Cmp->getOperand(1);
    // Guarded row-end check or a rotated check against len / stride + 1.
    if (Cmp->getPredicate() == ICmpInst::ICMP_UGT) {
      Offset X;
      if (!offset(L, X) || X.Stride * int64_t(Rows.Begin) + X.Low < 0 ||
          (R != F.getArg(1) && R != F.getArg(3)))
        return false;
      auto &Limit = R == F.getArg(1) ? MinSrc : MinDst;
      Limit =
          std::max(Limit, uint64_t(X.Stride * int64_t(Rows.End - 1) + X.High));
      return true;
    }
    auto *Plus = dyn_cast<BinaryOperator>(R);
    if (L != Rows.Index || Cmp->getPredicate() != ICmpInst::ICMP_EQ || !Plus ||
        Plus->getOpcode() != Instruction::Add ||
        !PatternMatch::match(Plus->getOperand(1), PatternMatch::m_One()))
      return false;
    auto *Div = dyn_cast<BinaryOperator>(Plus->getOperand(0));
    if (!Div || Div->getOpcode() != Instruction::LShr ||
        Div->getOperand(0) != F.getArg(1) || Div->isExact())
      return false;
    auto *Pow = dyn_cast<ConstantInt>(Div->getOperand(1));
    if (!Pow || Pow->isZero() || Pow->getZExtValue() > 30)
      return false;
    MinSrc = std::max(MinSrc, (Rows.End - 1) << Pow->getZExtValue());
    return true;
  }

  bool pure(BasicBlock *BB, PHINode *Allowed) {
    if (BB->isEHPad() || BB->hasAddressTaken())
      return false;
    for (auto &I : *BB) {
      if (&I == Allowed || I.isTerminator())
        continue;
      if (isa<FreezeInst>(I) && BB == &F.getEntryBlock())
        return false;
      if (isa<ICmpInst>(I) && !I.getOperand(0)->getType()->isIntegerTy())
        return false;
      for (Value *V : I.operands()) {
        if (isa<Argument, Instruction, ConstantInt, ConstantDataVector,
                ConstantAggregateZero>(V))
          continue;
        if (isa<Function>(V) && isa<IntrinsicInst>(I))
          continue;
        return false;
      }
      if (auto *R = dyn_cast<LoadInst>(&I)) {
        if (BB == &F.getEntryBlock() || !R->isSimple() ||
            !access(R->getPointerOperand(), R->getType(), false))
          return false;
      } else if (auto *S = dyn_cast<StoreInst>(&I)) {
        if (BB == &F.getEntryBlock() || !S->isSimple() ||
            !access(S->getPointerOperand(), S->getValueOperand()->getType(),
                    true))
          return false;
      } else if (auto *C = dyn_cast<IntrinsicInst>(&I)) {
        if (C->hasOperandBundles() || C->isConvergent() || C->isMustTailCall())
          return false;
        if (C->getIntrinsicID() != Intrinsic::x86_sse2_pavg_b &&
            C->getIntrinsicID() != Intrinsic::x86_avx2_pavg_b)
          return false;
      } else if (isa<BinaryOperator, ZExtInst, SExtInst, TruncInst, FreezeInst,
                     BitCastInst>(I)) {
        if (!I.getType()->isIntOrIntVectorTy() ||
            !I.getOperand(0)->getType()->isIntOrIntVectorTy())
          return false;
      } else if (!isa<ICmpInst, GetElementPtrInst>(I))
        return false;
    }
    return true;
  }

  bool matchLoop() {
    auto *Entry = &F.getEntryBlock();
    if (!Rows.match(Outer) || Rows.Step != 1 || Rows.End - Rows.Begin < 128 ||
        Outer.getLoopPreheader() != Entry || !pure(Entry, nullptr) ||
        !isa<UncondBrInst>(Entry->getTerminator()) || Outer.getNumBlocks() > 24)
      return false;
    auto *Back = Outer.getLoopLatch();
    auto *Exit = Back->getTerminator()->getSuccessor(0);
    if (Exit->size() != 1 || !isa<ReturnInst>(Exit->getTerminator()))
      return false;
    for (auto *L : Outer.getSubLoops()) {
      if (L->getNumBlocks() != 1 || !L->isInnermost())
        return false;
      Counted Col;
      if (!Col.match(*L))
        return false;
      Columns.push_back(Col);
    }
    if (Columns.empty() || Columns.size() > 4)
      return false;
    // A linear row body with single-block counted inner loops. No
    // loop-carried information other than the row and column counters.
    SmallPtrSet<BasicBlock *, 32> Seen;
    auto *BB = Outer.getHeader();
    while (BB != Back) {
      if (!Seen.insert(BB).second || !Outer.contains(BB))
        return false;
      PHINode *Allowed = BB == Outer.getHeader() ? Rows.Index : nullptr;
      for (auto &C : Columns)
        if (C.Index->getParent() == BB)
          Allowed = C.Index;
      if (!pure(BB, Allowed))
        return false;
      auto *T = BB->getTerminator();
      if (auto *Br = dyn_cast<CondBrInst>(T)) {
        if (Allowed && Allowed != Rows.Index)
          BB = Br->getSuccessor(0);
        else if (guard(Br))
          BB = Br->getSuccessor(1);
        else
          return false;
      } else if (auto *Br = dyn_cast<UncondBrInst>(T))
        BB = Br->getSuccessor(0);
      else
        return false;
    }
    return Seen.size() + 1 == Outer.getNumBlocks() && pure(Back, nullptr) &&
           Reads && Writes && MinSrc && MinDst &&
           (Rows.End - Rows.Begin) * Stride >= (1U << 22);
  }

  void outline(StringRef Runtime) {
    auto &M = *F.getParent();
    auto &C = F.getContext();
    Type *I64 = Type::getInt64Ty(C), *Ptr = PointerType::getUnqual(C);
    auto *Void = Type::getVoidTy(C);
    auto *Data = StructType::get(C, {Ptr, I64, Ptr, I64});
    auto *Tasks = FunctionType::get(Void, {Ptr, I64, I64, Ptr}, false);
    auto *Range = Function::Create(
        FunctionType::get(Void, {Ptr, I64, Ptr, I64, I64, I64}, false),
        GlobalValue::InternalLinkage, "row.range", &M);
    Range->setCallingConv(F.getCallingConv());
    ValueToValueMapTy Map;
    for (auto &A : F.args())
      Map[&A] = Range->getArg(A.getArgNo());
    SmallVector<ReturnInst *, 4> Returns;
    CloneFunctionInto(Range, &F, Map, CloneFunctionChangeType::LocalChangesOnly,
                      Returns);
    auto *Row = cast<PHINode>(Map[Rows.Index]);
    Row->setIncomingValueForBlock(&Range->getEntryBlock(), Range->getArg(4));
    cast<ICmpInst>(Map[Rows.Done])->setOperand(1, Range->getArg(5));

    auto *Worker =
        Function::Create(FunctionType::get(Void, {Ptr, I64, I64}, false),
                         GlobalValue::InternalLinkage, "row.chunk", &M);
    IRBuilder<> B(BasicBlock::Create(C, "entry", Worker));
    SmallVector<Value *, 6> Args;
    for (unsigned I = 0; I < 4; ++I) {
      auto *Slot = B.CreateStructGEP(Data, Worker->getArg(0), I);
      Args.push_back(B.CreateLoad(Data->getElementType(I), Slot));
    }
    Args.push_back(Worker->getArg(1));
    Args.push_back(Worker->getArg(2));
    auto *Call = B.CreateCall(Range, Args);
    Call->setCallingConv(Range->getCallingConv());
    B.CreateRetVoid();

    auto *Old = &F.getEntryBlock();
    auto *Test = BasicBlock::Create(C, "partition", &F, Old);
    auto *Fast = BasicBlock::Create(C, "rows", &F, Old);
    B.SetInsertPoint(Test);
    auto Enough = [&](Argument *A, uint64_t N) {
      return B.CreateAnd(B.CreateICmpUGE(A, B.getInt64(N)),
                         B.CreateICmpSGE(A, B.getInt64(0)));
    };
    B.CreateCondBr(
        B.CreateAnd(Enough(F.getArg(1), MinSrc), Enough(F.getArg(3), MinDst)),
        Fast, Old);
    B.SetInsertPoint(Fast);
    auto *Shared = B.CreateAlloca(Data);
    for (auto &A : F.args())
      B.CreateStore(&A, B.CreateStructGEP(Data, Shared, A.getArgNo()));
    B.CreateCall(
        M.getOrInsertFunction(Runtime, Tasks),
        {Shared, B.getInt64(Rows.Begin), B.getInt64(Rows.End), Worker});
    B.CreateRetVoid();
  }
};

bool unrestricted(const Function &F) {
  return !F.hasFnAttribute(Attribute::NoSync) &&
         !F.hasFnAttribute(Attribute::NoFree) &&
         !F.hasFnAttribute(Attribute::WillReturn) &&
         !F.hasFnAttribute(Attribute::Speculatable) &&
         F.getMemoryEffects() == MemoryEffects::unknown() &&
         !F.getMetadata(LLVMContext::MD_type) &&
         !F.getMetadata(LLVMContext::MD_kcfi_type);
}
bool eligible(Function &F, Function &Entry) {
  if (F.isDeclaration() || !F.hasLocalLinkage() || F.hasOptNone() ||
      F.hasOptSize() || F.hasGC() || F.hasProfileData() ||
      F.isPresplitCoroutine() || F.getSubprogram() ||
      F.getInstructionCount() > 1024 || F.isVarArg() || F.arg_size() != 4 ||
      !F.getReturnType()->isVoidTy() || F.hasFnAttribute(Attribute::Naked) ||
      F.hasFnAttribute(Attribute::Convergent) ||
      F.hasFnAttribute(Attribute::ReturnsTwice) ||
      F.hasFnAttribute(Attribute::StrictFP) || !unrestricted(F) ||
      F.use_empty() || F.getCallingConv() != CallingConv::Fast ||
      F.hasFnAttribute(Attribute::NullPointerIsValid) ||
      F.getParent()->getTargetTriple().getArch() != Triple::x86_64 ||
      !F.getParent()->getTargetTriple().isOSLinux() ||
      F.getParent()->getTargetTriple().getEnvironment() != Triple::GNU ||
      F.getDataLayout().getTypeAllocSize(Type::getInt8Ty(F.getContext())) !=
          1 ||
      F.getDataLayout().getPointerSizeInBits(0) != 64 ||
      F.getDataLayout().getIndexSizeInBits(0) != 64 ||
      F.getDataLayout().getAllocaAddrSpace() != 0 ||
      F.getDataLayout().isNonIntegralAddressSpace(0) ||
      F.getDataLayout().hasUnstableRepresentation(0U) ||
      F.getDataLayout().hasExternalState(0U))
    return false;
  for (Attribute A : F.getAttributes().getFnAttrs())
    if (A.isEnumAttribute() && Attribute::getNameFromAttrKind(A.getKindAsEnum())
                                   .starts_with("sanitize_"))
      return false;
  for (unsigned I = 0; I < 4; I++) {
    auto *A = F.getArg(I);
    if (!A->hasAttribute(Attribute::NoUndef))
      return false;
    for (Attribute Attr : F.getAttributes().getParamAttrs(I)) {
      if (Attr.isStringAttribute())
        return false;
      switch (Attr.getKindAsEnum()) {
      case Attribute::NoAlias:
      case Attribute::NoFree:
      case Attribute::NoUndef:
      case Attribute::NonNull:
      case Attribute::ReadOnly:
      case Attribute::WriteOnly:
      case Attribute::Captures:
      case Attribute::Range:
      case Attribute::Alignment:
        break;
      default:
        return false;
      }
    }
    if (I % 2 == 1) {
      if (!A->getType()->isIntegerTy(64))
        return false;
    } else if (!A->getType()->isPointerTy() ||
               A->getType()->getPointerAddressSpace() ||
               !A->hasAttribute(Attribute::NoAlias) || !A->hasNoCaptureAttr() ||
               !A->hasAttribute(Attribute::NoFree) ||
               !A->hasAttribute(Attribute::NonNull) ||
               !A->hasAttribute(I == 0 ? Attribute::ReadOnly
                                       : Attribute::WriteOnly))
      return false;
  }
  for (User *Use : F.users()) {
    auto *C = dyn_cast<CallBase>(Use);
    if (!C || C->getCalledFunction() != &F || C->isMustTailCall() ||
        C->getFunction() != &Entry || C->hasOperandBundles() ||
        C->hasFnAttr(Attribute::WillReturn) ||
        C->hasFnAttr(Attribute::NoSync) || C->hasFnAttr(Attribute::NoFree) ||
        C->getMemoryEffects() != MemoryEffects::unknown())
      return false;
  }
  return true;
}

struct ParallelRows : OptionalPassInfoMixin<ParallelRows> {
  PreservedAnalyses run(Module &M, ModuleAnalysisManager &AM) {
    Function *Entry = nullptr;
    StringRef Runtime;
    for (auto &F : M)
      if (F.hasFnAttribute("rust-row-runtime")) {
        if (Entry || !unrestricted(F) || !F.hasOneUse())
          return PreservedAnalyses::all();
        Entry = &F;
        Runtime = F.getFnAttribute("rust-row-runtime").getValueAsString();
      }
    if (!Entry || Runtime.empty() || M.getNamedValue(Runtime))
      return PreservedAnalyses::all();
    auto *Store = dyn_cast<StoreInst>(*Entry->user_begin());
    if (!Store || !Store->isSimple() || !unrestricted(*Store->getFunction()) ||
        Store->getFunction()->getName() != "main" ||
        !isa<AllocaInst>(Store->getPointerOperand()))
      return PreservedAnalyses::all();
    auto &FAM =
        AM.getResult<FunctionAnalysisManagerModuleProxy>(M).getManager();
    for (auto &F : M) {
      if (!eligible(F, *Entry))
        continue;
      auto &LI = FAM.getResult<LoopAnalysis>(F);
      if (LI.getTopLevelLoops().size() != 1)
        continue;
      Partition Plan(F, **LI.begin());
      if (!Plan.matchLoop())
        continue;
      Plan.outline(Runtime);
      return PreservedAnalyses::none();
    }
    return PreservedAnalyses::all();
  }
};
} // namespace row_loops
} // namespace
