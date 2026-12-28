// Coalesce the live half of private two-field records. Keep the allocation
// and its layout at both allocator calls unchanged. A smaller stride reduces
// the number of pages and cache lines touched during initialization.
#pragma once

#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Support/MathExtras.h"
#include "llvm/Transforms/Utils/Local.h"

namespace {
namespace compact_fields {
using namespace llvm;

static bool rustAllocation(CallInst *Call, AllocFnKind Kind) {
  auto *F = Call->getCalledFunction();
  if (!F || !F->isDeclaration() || F->isVarArg() || Call->hasOperandBundles() ||
      !Call->doesNotThrow() || Call->hasFnAttr(Attribute::NoBuiltin) ||
      Call->getFunctionType() != F->getFunctionType() ||
      Call->getCallingConv() != F->getCallingConv() ||
      !F->hasFnAttribute("alloc-family") ||
      F->getFnAttribute("alloc-family").getValueAsString() != "__rust_alloc" ||
      F->getAttributes().getAllocKind() != Kind)
    return false;
  unsigned I = Kind == AllocFnKind::Free ? 1 : 0;
  if (Call->arg_size() != I + 2 ||
      !Call->getArgOperand(I)->getType()->isIntegerTy(64) ||
      !Call->getArgOperand(I + 1)->getType()->isIntegerTy(64))
    return false;
  if (I)
    return Call->getType()->isVoidTy() &&
           F->hasParamAttribute(0, Attribute::AllocatedPointer);
  return F->hasParamAttribute(1, Attribute::AllocAlign) &&
         F->hasFnAttribute(Attribute::AllocSize) &&
         F->getFnAttribute(Attribute::AllocSize).getAllocSizeArgs() ==
             std::make_pair(0u, std::optional<unsigned>{});
}

static bool pack(CallInst *Base) {
  if (!Base->getType()->isPointerTy() ||
      Base->getType()->getPointerAddressSpace() ||
      !Base->hasRetAttr(Attribute::NoAlias) ||
      !Base->hasRetAttr(Attribute::NoUndef) ||
      !rustAllocation(Base, AllocFnKind::Alloc | AllocFnKind::Uninitialized |
                                AllocFnKind::Aligned) ||
      Base->getRetDereferenceableOrNullBytes() < 4096 ||
      !Base->hasNUsesOrMore(4) || !isa<ConstantInt>(Base->getArgOperand(0)) ||
      !isa<ConstantInt>(Base->getArgOperand(1)))
    return false;
  SmallVector<StoreInst *, 4> Unread;
  SmallVector<GetElementPtrInst *, 4> Fields;
  unsigned Width = 0;
  bool Stored = false, Loaded = false, Freed = false;
  // No address may escape. All accesses have to be simple integer accesses
  // to a single field, with no reads of the first field.
  for (auto *U : Base->users()) {
    if (auto *C = dyn_cast<ICmpInst>(U);
        C && C->isEquality() && isa<ConstantPointerNull>(C->getOperand(1)))
      continue;
    if (auto *C = dyn_cast<CallInst>(U);
        C && C->arg_size() == 3 && C->getArgOperand(0) == Base &&
        C->getArgOperand(1) == Base->getArgOperand(0) &&
        C->getArgOperand(2) == Base->getArgOperand(1) &&
        rustAllocation(C, AllocFnKind::Free)) {
      Freed = true;
      continue;
    }
    auto *Row = dyn_cast<GetElementPtrInst>(U);
    if (!Row || !Row->getType()->isPointerTy() || !Row->isInBounds() ||
        !Row->hasNoUnsignedWrap() || Row->getPointerOperand() != Base ||
        Row->getNumIndices() != 1 ||
        !Row->getOperand(1)->getType()->isIntegerTy(64))
      return false;
    auto *A = dyn_cast<ArrayType>(Row->getSourceElementType());
    if (!A || !A->getElementType()->isIntegerTy(8) ||
        !isPowerOf2_64(A->getNumElements()) || A->getNumElements() < 2 ||
        A->getNumElements() > 16 || (Width && A->getNumElements() != Width * 2))
      return false;
    Width = A->getNumElements() / 2;
    for (auto *Member : Row->users()) {
      if (auto *S = dyn_cast<StoreInst>(Member)) {
        if (S->getPointerOperand() != Row || !S->isSimple() ||
            !S->getValueOperand()->getType()->isIntegerTy(Width * 8))
          return false;
        Unread.push_back(S);
        continue;
      }
      auto *Field = dyn_cast<GetElementPtrInst>(Member);
      if (!Field || !Field->isInBounds() || !Field->hasNoUnsignedWrap() ||
          Field->getNumIndices() != 1 || Field->getPointerOperand() != Row ||
          !Field->getSourceElementType()->isIntegerTy(8))
        return false;
      auto *K = dyn_cast<ConstantInt>(Field->getOperand(1));
      if (!K || K->getBitWidth() != 64 || K->getZExtValue() != Width)
        return false;
      for (auto *Access : Field->users()) {
        if (cast<Instruction>(Access)->hasMetadata(
                LLVMContext::MD_invariant_group))
          return false;
        if (auto *S = dyn_cast<StoreInst>(Access)) {
          if (!S->isSimple() || S->getPointerOperand() != Field ||
              !S->getValueOperand()->getType()->isIntegerTy(Width * 8))
            return false;
          Stored = true;
        } else if (auto *R = dyn_cast<LoadInst>(Access)) {
          if (!R->isSimple() || R->getPointerOperand() != Field ||
              !R->getType()->isIntegerTy(Width * 8))
            return false;
          Loaded = true;
        } else
          return false;
      }
      Fields.push_back(Field);
    }
  }
  if (!Stored || !Loaded || !Freed || Unread.empty())
    return false;
  for (auto *S : Unread)
    S->eraseFromParent();
  for (auto *Field : Fields) {
    auto *Row = cast<GetElementPtrInst>(Field->getPointerOperand());
    IRBuilder<> B(Field);
    // Every old offset is 2*i*Width + Width with no unsigned wrap.
    // The new i*Width lies in the same allocation. Keep all original bounds
    // checks and reduce any stronger alignment promise on the moved access.
    auto *Ptr = B.CreateGEP(ArrayType::get(B.getInt8Ty(), Width), Base,
                            Row->getOperand(1));
    for (auto *U : Field->users()) {
      if (auto *S = dyn_cast<StoreInst>(U))
        S->setAlignment(std::min(S->getAlign(), Align(Width)));
      else {
        auto *R = cast<LoadInst>(U);
        R->setAlignment(std::min(R->getAlign(), Align(Width)));
      }
    }
    Field->replaceAllUsesWith(Ptr);
    RecursivelyDeleteTriviallyDeadInstructions(Field);
  }
  return true;
}

struct CompactPrivateFields : OptionalPassInfoMixin<CompactPrivateFields> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &) {
    const auto &DL = F.getDataLayout();
    if (F.hasOptNone() || F.hasOptSize() || F.hasGC() ||
        F.isPresplitCoroutine() || F.hasFnAttribute(Attribute::Naked) ||
        F.hasFnAttribute(Attribute::ReturnsTwice) ||
        F.hasFnAttribute(Attribute::NullPointerIsValid) ||
        DL.getTypeAllocSize(Type::getInt8Ty(F.getContext())) != 1 ||
        DL.getPointerSizeInBits(0) != 64 || DL.getIndexSizeInBits(0) != 64 ||
        DL.isNonIntegralAddressSpace(0) || DL.hasUnstableRepresentation(0U) ||
        DL.hasExternalState(0U))
      return PreservedAnalyses::all();
    for (Attribute A : F.getAttributes().getFnAttrs())
      if (A.isEnumAttribute() &&
          Attribute::getNameFromAttrKind(A.getKindAsEnum())
              .starts_with("sanitize_"))
        return PreservedAnalyses::all();
    for (auto &I : instructions(F))
      if (auto *C = dyn_cast<CallInst>(&I); C && pack(C))
        return PreservedAnalyses::none();
    return PreservedAnalyses::all();
  }
};
} // namespace compact_fields
} // namespace
