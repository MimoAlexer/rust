// Evaluate several calls to a read-only recursive function together. Only
// lane-local integer operations can vary. The traversal and its checks stay
// scalar.
#pragma once

#include "llvm/ADT/PostOrderIterator.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Transforms/Utils/Cloning.h"
namespace {
namespace traversals {
using namespace llvm;

// Only internal, direct, ordinary integer and pointer arguments are supported.
// In particular an ABI-visible parameter attribute could change the calling
// convention when the scalar result becomes a vector.
bool plainABI(AttributeList Attrs, unsigned Count) {
  for (unsigned I = 0; I < Count; I++) {
    for (Attribute A : Attrs.getParamAttrs(I)) {
      if (A.isStringAttribute())
        return false;
      switch (A.getKindAsEnum()) {
      case Attribute::NoAlias:
      case Attribute::NoUndef:
      case Attribute::NoFree:
      case Attribute::ReadOnly:
      case Attribute::Alignment:
      case Attribute::NonNull:
      case Attribute::Captures:
      case Attribute::Range:
      case Attribute::Dereferenceable:
      case Attribute::DereferenceableOrNull:
        break;
      default:
        return false;
      }
    }
  }
  for (Attribute A : Attrs.getRetAttrs())
    if (A.isStringAttribute() || (A.getKindAsEnum() != Attribute::NoUndef &&
                                  A.getKindAsEnum() != Attribute::Range))
      return false;
  return true;
}

bool plain(CallBase &C, Function &F) {
  return C.getCalledFunction() == &F &&
         plainABI(C.getAttributes(), F.arg_size()) &&
         C.getCallingConv() == F.getCallingConv() &&
         C.getFunctionType() == F.getFunctionType() && !C.hasOperandBundles() &&
         !C.isConvergent() && !C.isNoInline() && !C.cannotDuplicate() &&
         !C.cannotMerge() && !C.hasFnAttr(Attribute::ReturnsTwice);
}

// Between calls the only accepted instructions are plain loads. A compiler
// reload of a descriptor from the same stack slot also counts as invariant.
bool same(Value *A, Value *B, InvokeInst *First, InvokeInst *Current) {
  if (!isGuaranteedNotToBeUndefOrPoison(A))
    return false;
  if (A == B)
    return true;
  auto *L = dyn_cast<LoadInst>(A), *R = dyn_cast<LoadInst>(B);
  if (!L || !R || !L->isSimple() || !R->isSimple() ||
      L->getPointerOperand() != R->getPointerOperand() ||
      L->getParent() != First->getParent() ||
      R->getParent() != Current->getParent())
    return false;
  Value *Ptr = L->getPointerOperand();
  if (auto *G = dyn_cast<GetElementPtrInst>(Ptr)) {
    if (!G->hasAllConstantIndices())
      return false;
    Ptr = G->getPointerOperand();
  }
  if (!isa<AllocaInst>(Ptr))
    return false;
  for (Instruction *I = L->getNextNode(); I != First; I = I->getNextNode()) {
    if (auto *Load = dyn_cast<LoadInst>(I); Load && Load->isSimple())
      continue;
    if (auto *Assume = dyn_cast<AssumeInst>(I);
        Assume && !Assume->hasOperandBundles())
      continue;
    if (isa<CallBase, FenceInst>(I) || I->mayReadOrWriteMemory())
      return false;
  }
  return true;
}

// Only the returned integer may depend on the last argument. Branches,
// addresses, recursive arguments and panic paths must be identical across
// lanes.
bool legal(Function &F, Argument *Param, SmallPtrSetImpl<Value *> &Varying) {
  bool Recursive = false;
  Varying.insert(Param);
  for (auto &BB : F) {
    if (BB.isEHPad() || BB.hasAddressTaken())
      return false;
    for (auto &I : BB) {
      if (auto *L = dyn_cast<LoadInst>(&I)) {
        if (!L->isSimple())
          return false;
      } else if (auto *C = dyn_cast<CallInst>(&I)) {
        if (C->isMustTailCall() || C->isConvergent() ||
            C->hasOperandBundles() || C->cannotMerge() || C->canReturnTwice() ||
            C->isInlineAsm() || C->cannotDuplicate())
          return false;
        if (plain(*C, F)) {
          if (C->getArgOperand(Param->getArgNo()) != Param)
            return false;
          Recursive = true;
          Varying.insert(C);
        } else if (C->getIntrinsicID() !=
                       Intrinsic::experimental_noalias_scope_decl &&
                   !(C->getCalledFunction() && C->doesNotReturn() &&
                     C->hasFnAttr(Attribute::Cold) &&
                     isa<UnreachableInst>(C->getNextNode())))
          return false;
      } else if (!isa<BinaryOperator, CastInst, GetElementPtrInst, ICmpInst,
                      SelectInst, PHINode, ReturnInst, CondBrInst, UncondBrInst,
                      SwitchInst, UnreachableInst>(I))
        return false;
    }
  }
  if (!Recursive ||
      llvm::size(ReversePostOrderTraversal<Function *>(&F)) != F.size())
    return false;
  SmallVector<Value *> Work(Varying.begin(), Varying.end());
  while (!Work.empty()) {
    Value *V = Work.pop_back_val();
    for (Use &U : V->uses()) {
      auto *I = dyn_cast<Instruction>(U.getUser());
      if (!I)
        return false;
      if (isa<ReturnInst>(I))
        continue;
      if (auto *C = dyn_cast<CallInst>(I)) {
        if (V == Param && plain(*C, F) && C->isArgOperand(&U) &&
            C->getArgOperandNo(&U) == Param->getArgNo())
          continue;
        return false;
      }
      if (!I->getType()->isIntegerTy() ||
          I->getType()->getIntegerBitWidth() > 64)
        return false;
      if (auto *P = dyn_cast<PHINode>(I)) {
        SmallPtrSet<BasicBlock *, 4> Seen;
        for (auto *BB : P->blocks())
          if (!Seen.insert(BB).second)
            return false;
      }
      switch (I->getOpcode()) {
      case Instruction::Add:
      case Instruction::Sub:
      case Instruction::Mul:
      case Instruction::And:
      case Instruction::Xor:
      case Instruction::Or:
      case Instruction::PHI:
      case Instruction::SExt:
      case Instruction::ZExt:
      case Instruction::Trunc:
      case Instruction::ICmp:
      case Instruction::Select:
        break;
      case Instruction::SRem:
      case Instruction::URem: {
        auto *D = dyn_cast<ConstantInt>(I->getOperand(1));
        if (!D || D->isZero() || D->isNegative())
          return false;
        break;
      }
      default:
        return false;
      }
      if (Varying.insert(I).second)
        Work.push_back(I);
    }
  }
  return true;
}

// Copy the control flow once. Widen only the values marked by legal(),
// including recursive results. Patch loop-carried PHIs after creating all
// lanes.
Function *specialize(Function &F, Argument *Param, ArrayRef<Constant *> Values,
                     const SmallPtrSetImpl<Value *> &Varying) {
  unsigned N = Values.size();
  auto vec = [&](Type *T) { return FixedVectorType::get(T, N); };
  auto *FT = FunctionType::get(vec(F.getReturnType()),
                               F.getFunctionType()->params(), false);
  auto *G =
      Function::Create(FT, GlobalValue::InternalLinkage, F.getAddressSpace(),
                       F.getName() + ".batch", F.getParent());
  ValueToValueMapTy Map;
  for (auto &A : F.args())
    Map[&A] = G->getArg(A.getArgNo());
  SmallVector<ReturnInst *> Returns;
  CloneFunctionInto(G, &F, Map, CloneFunctionChangeType::LocalChangesOnly,
                    Returns);
  G->setAttributes(G->getAttributes().removeAttributesAtIndex(
      F.getContext(), AttributeList::ReturnIndex));
  DenseMap<Value *, Value *> Wide;
  Wide[Param] = ConstantVector::get(Values);
  SmallVector<Instruction *> Old;
  SmallVector<PHINode *> Phis;
  auto widen = [&](IRBuilder<> &B, Value *V) -> Value * {
    if (auto *X = Wide.lookup(V))
      return X;
    if (Varying.contains(V))
      return nullptr;
    return B.CreateVectorSplat(N, MapValue(V, Map));
  };
  for (BasicBlock *BB : ReversePostOrderTraversal<Function *>(&F)) {
    for (Instruction &I : *BB) {
      if (!Varying.contains(&I) && !isa<ReturnInst>(I))
        continue;
      auto *J = cast<Instruction>(Map[&I]);
      Old.push_back(J);
      IRBuilder<> B(J);
      auto arg = [&](unsigned i) { return widen(B, I.getOperand(i)); };
      if (auto *P = dyn_cast<PHINode>(&I)) {
        Phis.push_back(P);
        Wide[P] = B.CreatePHI(vec(P->getType()), P->getNumIncomingValues());
      } else if (auto *C = dyn_cast<CallInst>(J)) {
        SmallVector<Value *> Args(C->args());
        auto *R = B.CreateCall(G, Args);
        R->setCallingConv(F.getCallingConv());
        Wide[&I] = R;
      } else if (isa<ReturnInst>(I))
        B.CreateRet(arg(0));
      else if (auto *Op = dyn_cast<BinaryOperator>(&I))
        Wide[&I] = B.CreateBinOp(Op->getOpcode(), arg(0), arg(1));
      else if (auto *Cast = dyn_cast<CastInst>(&I))
        Wide[&I] =
            B.CreateCast(Cast->getOpcode(), arg(0), vec(Cast->getType()));
      else if (auto *Cmp = dyn_cast<ICmpInst>(&I))
        Wide[&I] = B.CreateICmp(Cmp->getPredicate(), arg(0), arg(1));
      else
        Wide[&I] = B.CreateSelect(arg(0), arg(1), arg(2));
    }
  }
  for (PHINode *P : Phis) {
    auto *Q = cast<PHINode>(Wide[P]);
    for (unsigned i = 0; i < P->getNumIncomingValues(); i++) {
      auto *Pred = cast<BasicBlock>(Map[P->getIncomingBlock(i)]);
      IRBuilder<> B(Pred->getTerminator());
      Value *V = widen(B, P->getIncomingValue(i));
      if (!V) {
        G->eraseFromParent();
        return nullptr;
      }
      Q->addIncoming(V, Pred);
    }
  }
  for (auto *I : Old)
    I->dropAllReferences();
  for (auto *I : Old)
    I->eraseFromParent();
  return G;
}

bool eligible(InvokeInst *First) {
  Function *F = First->getCalledFunction();
  Function *Caller = First->getFunction();
  if (!F || !F->hasLocalLinkage() || F->isDeclaration() || F->isVarArg() ||
      F->hasFnAttribute(Attribute::NoInline) ||
      F->hasFnAttribute(Attribute::NoMerge) || F->getSubprogram() ||
      Caller->getSubprogram() || F->hasAddressTaken() ||
      F->hasPersonalityFn() || F->hasPrefixData() || F->hasPrologueData() ||
      F->getMetadata(LLVMContext::MD_type) ||
      F->getMetadata(LLVMContext::MD_kcfi_type) ||
      !plainABI(F->getAttributes(), F->arg_size()) || F->hasOptNone() ||
      F->hasOptSize() || F->hasGC() || F->getInstructionCount() > 256 ||
      F->arg_empty() || !F->getReturnType()->isIntegerTy(64) ||
      !plain(*First, *F) || F->getCallingConv() != CallingConv::Fast ||
      First->getFunction() == F || !First->getUnwindDest()->phis().empty())
    return false;
  for (auto *Fn : {F, Caller}) {
    if (Fn->hasFnAttribute(Attribute::NoImplicitFloat) ||
        Fn->hasFnAttribute(Attribute::Naked) ||
        Fn->hasFnAttribute(Attribute::ReturnsTwice) ||
        Fn->isPresplitCoroutine() || Fn->hasGC() ||
        Fn->hasFnAttribute(Attribute::Convergent) ||
        Fn->hasFnAttribute(Attribute::StrictFP) ||
        Fn->hasFnAttribute(Attribute::DisableSanitizerInstrumentation) ||
        Fn->hasFnAttribute("use-soft-float") ||
        Fn->hasFnAttribute(Attribute::NoRedZone))
      return false;
    for (Attribute A : Fn->getAttributes().getFnAttrs())
      if (A.isEnumAttribute() &&
          Attribute::getNameFromAttrKind(A.getKindAsEnum())
              .starts_with("sanitize_"))
        return false;
  }
  for (auto K : {"target-cpu", "target-features"})
    if (F->getFnAttribute(K) != Caller->getFnAttribute(K))
      return false;
  if (F->hasFnAttribute("target-features")) {
    auto Features = F->getFnAttribute("target-features").getValueAsString();
    if (llvm::any_of(llvm::split(Features, ','), [](StringRef Feature) {
          return Feature == "-sse" || Feature == "-sse2" ||
                 Feature == "+soft-float";
        }))
      return false;
  }
  unsigned Last = F->arg_size() - 1;
  Argument *Param = F->getArg(Last);
  if (!Param->getType()->isIntegerTy(64))
    return false;
  for (auto &A : F->args())
    if (!(A.getType()->isPointerTy() || A.getType()->isIntegerTy()) ||
        A.hasByValAttr() || A.hasInAllocaAttr() || A.hasStructRetAttr())
      return false;
  return true;
}

// Require an uninterrupted chain of invokes with one common unwind edge.
// If the scalar traversal panics, the combined traversal takes that same edge.
bool batch(InvokeInst *First) {
  if (!eligible(First))
    return false;
  auto *F = First->getCalledFunction();
  unsigned Last = F->arg_size() - 1;
  Argument *Param = F->getArg(Last);
  SmallVector<InvokeInst *> Calls;
  SmallVector<Constant *> Values;
  for (auto *C = First; C && Calls.size() < 8;) {
    if (is_contained(Calls, C) || !plain(*C, *F) ||
        C->getUnwindDest() != First->getUnwindDest() ||
        C->getNormalDest()->getSinglePredecessor() != C->getParent() ||
        !C->getNormalDest()->phis().empty())
      break;
    auto *V = dyn_cast<ConstantInt>(C->getArgOperand(Last));
    if (!V)
      break;
    for (unsigned i = 0; i < Last; i++)
      if (!same(First->getArgOperand(i), C->getArgOperand(i), First, C))
        return false;
    Values.push_back(V);
    Calls.push_back(C);
    auto *BB = C->getNormalDest();
    for (auto &I : *BB) {
      if (I.isTerminator())
        break;
      auto *L = dyn_cast<LoadInst>(&I);
      if (!L || !L->isSimple()) {
        BB = nullptr;
        break;
      }
    }
    C = BB ? dyn_cast<InvokeInst>(BB->getTerminator()) : nullptr;
  }
  if (Calls.size() < 2)
    return false;
  SmallPtrSet<Value *, 32> Varying;
  if (!legal(*F, Param, Varying))
    return false;
  Function *G = specialize(*F, Param, Values, Varying);
  if (!G)
    return false;
  IRBuilder<> B(First);
  SmallVector<Value *> Args(First->args());
  auto *Combined =
      B.CreateInvoke(G, First->getNormalDest(), First->getUnwindDest(), Args);
  Combined->setCallingConv(F->getCallingConv());
  B.SetInsertPoint(&*First->getNormalDest()->getFirstInsertionPt());
  for (unsigned i = 0; i < Calls.size(); i++) {
    auto *C = Calls[i];
    C->replaceAllUsesWith(B.CreateExtractElement(Combined, B.getInt32(i)));
  }
  for (auto *C : Calls) {
    if (C != First) {
      UncondBrInst::Create(C->getNormalDest(), C->getIterator());
      C->getUnwindDest()->removePredecessor(C->getParent());
    }
    C->eraseFromParent();
  }

  return true;
}
struct BatchTraversals : PassInfoMixin<BatchTraversals> {
  PreservedAnalyses run(Module &M, ModuleAnalysisManager &) {
    if (M.getTargetTriple().getArch() != Triple::x86_64 ||
        !M.getTargetTriple().isOSLinux())
      return PreservedAnalyses::all();
    SmallVector<WeakTrackingVH> Sites;
    for (Function &F : M) {
      if (F.isDeclaration() || F.hasOptNone() || F.hasOptSize())
        continue;
      for (BasicBlock *BB : ReversePostOrderTraversal<Function *>(&F))
        if (auto *C = dyn_cast<InvokeInst>(BB->getTerminator()))
          Sites.emplace_back(C);
    }
    bool Changed = false;
    for (auto &S : Sites)
      if (auto *C = dyn_cast_or_null<InvokeInst>(static_cast<Value *>(S)))
        Changed |= batch(C);
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};
} // namespace traversals
} // namespace
