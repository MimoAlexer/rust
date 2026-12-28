// Evaluate separable, positive three-tap sums of overlapping byte vectors.
// Each pair of result bytes shares the middle two inputs. Pack them into
// independent lanes without any additional memory accesses.
#pragma once

#include "llvm/ADT/StringExtras.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/ScalarEvolution.h"
#include "llvm/Analysis/TargetTransformInfo.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicsX86.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/PassManager.h"
#include "llvm/Support/MathExtras.h"
#include "llvm/Transforms/Utils/Local.h"
#include "llvm/Transforms/Utils/LoopUtils.h"

namespace {
namespace byte_sums {
using namespace llvm;

struct Row {
  Value *Base;
  LoadInst *Loads[3] = {};
  unsigned Weight[3] = {};
  unsigned Scale = 0;
};
using Rows = SmallVector<Row, 4>;

unsigned shiftAmount(Value *V) {
  if (auto *K = dyn_cast<ConstantInt>(V))
    return K->getLimitedValue(9);
  if (!V->getType()->isVectorTy())
    return 9;
  if (auto *C = dyn_cast<Constant>(V))
    if (auto *K = dyn_cast_or_null<ConstantInt>(C->getSplatValue()))
      return K->getLimitedValue(9);
  return 9;
}

// Match only a bounded tree of single-use additions, shifts and byte
// extensions in the block containing the final narrowing operation.
bool collect(Value *V, BasicBlock *BB, Rows &Input, unsigned Shift = 0,
             unsigned Depth = 0) {
  auto *I = dyn_cast<Instruction>(V);
  if (!I || I->getParent() != BB || !I->hasOneUse() || Depth > 24 || Shift > 7)
    return false;
  if (I->getOpcode() == Instruction::Add)
    return collect(I->getOperand(0), BB, Input, Shift, Depth + 1) &&
           collect(I->getOperand(1), BB, Input, Shift, Depth + 1);
  if (I->getOpcode() == Instruction::Shl)
    return collect(I->getOperand(0), BB, Input,
                   Shift + shiftAmount(I->getOperand(1)), Depth + 1);
  if (!isa<ZExtInst>(I) || I->hasNonNeg())
    return false;
  auto *Load = dyn_cast<LoadInst>(I->getOperand(0));
  // Scalar matching proposes a width only. Revalidate the actual vector
  // loads and their bases before doing any rewriting.
  if (!Load || !Load->isSimple() || !Load->hasOneUse() ||
      Load->getParent() != BB || Load->getPointerAddressSpace() != 0 ||
      !Load->getType()->isIntOrIntVectorTy(8) ||
      (Load->getType()->isVectorTy() && Load->hasMetadataOtherThanDebugLoc()))
    return false;

  unsigned Offset = 0;
  Value *Base = Load->getPointerOperand();
  if (auto *G = dyn_cast<GetElementPtrInst>(Base);
      G && G->isInBounds() && G->getNumIndices() == 1 &&
      G->getSourceElementType()->isIntegerTy(8)) {
    if (auto *C = dyn_cast<ConstantInt>(G->getOperand(1));
        C && C->getBitWidth() == 64 && C->getLimitedValue() <= 2) {
      Offset = C->getZExtValue();
      Base = G->getPointerOperand();
    }
  }
  auto R =
      llvm::find_if(Input, [Base](const Row &R) { return R.Base == Base; });
  if (R == Input.end()) {
    if (auto *Arg = dyn_cast<Argument>(Base);
        Arg && !Arg->hasAttribute(Attribute::NoUndef))
      return false;
    if (Input.size() == 8 || (Load->getType()->isVectorTy() &&
                              !isGuaranteedNotToBeUndefOrPoison(Base)))
      return false;
    Input.push_back({Base});
    R = Input.end() - 1;
  }
  if (R->Loads[Offset])
    return false;
  R->Loads[Offset] = Load;
  R->Weight[Offset] = 1u << Shift;
  return true;
}

// Compute the upper estimate P by averaging equally weighted groups.
// Each pairwise average rounds up by at most 1/2. With N levels,
// 0 <= P*2^N - S <= N*2^(N-1) for the exact sum S. Adding 2^N-1 still
// fits in a byte when N <= 6. Thus S modulo 256 suffices to recover the
// exact correction P - floor(S/2^N), without widening any lane.
Value *roundedByteSum(IRBuilder<> &B, Rows &Input, unsigned N,
                      FixedVectorType *VT) {
  auto Average = VT->getNumElements() == 16 ? Intrinsic::x86_sse2_pavg_b
                                            : Intrinsic::x86_avx2_pavg_b;
  Value *Mean[7] = {}, *Terms[7] = {};
  unsigned Highest = 0;
  for (auto &R : Input)
    for (unsigned I = 0; I < 3; ++I) {
      // Both calculations must see the same value for each byte.
      Value *V = B.CreateFreeze(R.Loads[I]);
      unsigned J = Log2_32(R.Weight[I]);
      Highest = std::max(Highest, J);
      auto &Bin = Terms[J];
      Bin = Bin ? B.CreateAdd(Bin, V) : V;
      // The processed weight never exceeds 2^N, so J cannot exceed N.
      while (Mean[J]) {
        V = B.CreateIntrinsic(Average, {}, {Mean[J], V});
        Mean[J] = nullptr;
        ++J;
      }
      Mean[J] = V;
    }
  Value *Low = Terms[Highest];
  while (Highest) {
    Low = B.CreateAdd(Low, Low);
    --Highest;
    if (Terms[Highest])
      Low = B.CreateAdd(Low, Terms[Highest]);
  }
  auto C = [&](unsigned X) {
    return ConstantVector::getSplat(VT->getElementCount(), B.getInt8(X));
  };
  auto *Upper = B.CreateOr(B.CreateShl(Mean[N], C(N)), C((1u << N) - 1));
  auto *Correction = B.CreateLShr(B.CreateSub(Upper, Low), C(N));
  return B.CreateSub(Mean[N], Correction);
}

enum class Mode { SelectWidth, Portable, AVX2 };

bool combine(TruncInst *Root, Mode M) {
  auto *VT = dyn_cast<FixedVectorType>(Root->getType());
  auto *Div = dyn_cast<BinaryOperator>(Root->getOperand(0));
  if (M == Mode::SelectWidth) {
    if (!Root->getType()->isIntegerTy(8))
      return false;
  } else if (!VT || !VT->getElementType()->isIntegerTy(8) ||
             (VT->getNumElements() != 16 &&
              (M == Mode::Portable || VT->getNumElements() != 32)))
    return false;
  if (Root->hasNoSignedWrap() || !Div ||
      !Div->getType()->isIntOrIntVectorTy(16) ||
      Div->getOpcode() != Instruction::LShr || Div->isExact() ||
      !Div->hasOneUse() || Div->getParent() != Root->getParent())
    return false;
  unsigned N = shiftAmount(Div->getOperand(1));
  Rows Input;
  if (N > 8 || !collect(Div->getOperand(0), Root->getParent(), Input) ||
      Input.size() < 2)
    return false;

  // The shifts give power-of-two coefficients, so the smallest coefficient
  // divides all three. Every row must share the same horizontal weights.
  unsigned Total = 0;
  unsigned W[3] = {};
  LoadInst *First = nullptr;
  for (auto &R : Input) {
    R.Scale = std::min({R.Weight[0], R.Weight[1], R.Weight[2]});
    if (!R.Scale)
      return false;
    for (unsigned I = 0; I < 3; ++I) {
      if (!R.Loads[I]->comesBefore(Root))
        return false;
      if (!First || R.Loads[I]->comesBefore(First))
        First = R.Loads[I];
      Total += R.Weight[I];
      unsigned Ratio = R.Weight[I] / R.Scale;
      if (W[I] && Ratio != W[I])
        return false;
      W[I] = Ratio;
    }
  }
  // All partial sums fit in signed i16; the final quotient fits in a byte.
  if (Total > 128 || Total > (1u << N) || W[1] < W[0] || W[1] < W[2])
    return false;
  // The overlapping bytes must have the same value at all three loads.
  for (auto *I = First->getNextNode(); I != Root; I = I->getNextNode())
    if (I->mayHaveSideEffects() || I->isAtomic() || isa<CallBase>(I))
      return false;

  if (M == Mode::SelectWidth)
    return true;
  IRBuilder<> B(Root);
  if (N <= 6 && Total == (1u << N)) {
    Root->replaceAllUsesWith(roundedByteSum(B, Input, N, VT));
    RecursivelyDeleteTriviallyDeadInstructions(Root);
    return true;
  }
  auto *Words = FixedVectorType::get(B.getInt16Ty(), VT->getNumElements() / 2);
  auto C = [&](unsigned X) {
    return ConstantVector::getSplat(Words->getElementCount(), B.getInt16(X));
  };
  auto Mul = [&](Value *V, unsigned K) -> Value * {
    return K == 1 ? V : B.CreateMul(V, C(K));
  };
  Value *Sums[4] = {};
  for (auto &R : Input) {
    // Freeze before bitcasting to keep poison in one byte from affecting
    // the adjacent byte. The middle load is covered by the other two.
    for (unsigned I : {0, 2}) {
      auto *Bits = B.CreateBitCast(B.CreateFreeze(R.Loads[I]), Words);
      for (unsigned J = 0; J < 2; ++J) {
        auto *Part = J ? B.CreateLShr(Bits, C(8)) : B.CreateAnd(Bits, C(255));
        auto *Term = Mul(Part, R.Scale);
        auto &Sum = Sums[I + J];
        Sum = Sum ? B.CreateAdd(Sum, Term) : Term;
      }
    }
  }

  // For four consecutive values a,b,c,d and weights x,y,z the two sums
  // are x*a+y*b+z*c and x*b+y*c+z*d. Both include x*b+z*c.
  auto *Shared = B.CreateAdd(Mul(Sums[1], W[0]), Mul(Sums[2], W[2]));
  auto Tap = [&](unsigned Edge, unsigned Middle, unsigned Weight) {
    auto *V = Mul(Sums[Edge], Weight);
    if (Weight != W[1])
      V = B.CreateAdd(V, Mul(Sums[Middle], W[1] - Weight));
    return B.CreateAdd(V, Shared);
  };
  auto *Even = B.CreateLShr(Tap(0, 1, W[0]), C(N));
  auto *Odd = B.CreateAnd(B.CreateShl(Tap(3, 2, W[2]), C(8 - N)), C(0xff00));
  Root->replaceAllUsesWith(B.CreateBitCast(B.CreateOr(Even, Odd), VT));
  RecursivelyDeleteTriviallyDeadInstructions(Root);
  return true;
}

struct PackedByteSums : OptionalPassInfoMixin<PackedByteSums> {
  enum Stage { SelectWidth, Fold };
  Stage Current;
  explicit PackedByteSums(Stage S = Fold) : Current(S) {}

  PreservedAnalyses run(Function &F, FunctionAnalysisManager &AM) {
    const auto &DL = F.getDataLayout();
    if (F.getParent()->getTargetTriple().getArch() != Triple::x86_64 ||
        !DL.isLittleEndian() || DL.getIndexSizeInBits(0) != 64 ||
        DL.getPointerSizeInBits(0) != 64 || DL.isNonIntegralAddressSpace(0) ||
        DL.hasUnstableRepresentation(0U) || DL.hasExternalState(0U) ||
        F.hasFnAttribute(Attribute::SanitizeType) || F.hasOptSize() ||
        F.hasOptNone() || F.hasFnAttribute(Attribute::NoImplicitFloat) ||
        F.hasFnAttribute("use-soft-float") ||
        F.hasFnAttribute(Attribute::SanitizeAddress) ||
        F.hasFnAttribute(Attribute::SanitizeThread) ||
        F.hasFnAttribute(Attribute::SanitizeMemory) ||
        F.hasFnAttribute(Attribute::SanitizeHWAddress) ||
        F.hasFnAttribute(Attribute::SanitizeMemTag))
      return PreservedAnalyses::all();
    bool AVX2 = false, DisableWide = false;
    if (F.hasFnAttribute("target-features"))
      for (auto Flag : llvm::split(
               F.getFnAttribute("target-features").getValueAsString(), ',')) {
        if (Flag == "-sse2" || Flag == "-sse" || Flag == "+soft-float")
          return PreservedAnalyses::all();
        AVX2 |= Flag == "+avx2";
        DisableWide |= Flag == "-ssse3" || Flag == "-sse3" ||
                       Flag == "-sse4.1" || Flag == "-sse4.2" ||
                       Flag == "-avx" || Flag == "-avx2";
      }
    Mode M = Mode::Portable;
    if (AVX2 && !DisableWide &&
        AM.getResult<TargetIRAnalysis>(F).getRegisterBitWidth(
            TargetTransformInfo::RGK_FixedWidthVector) ==
            TypeSize::getFixed(256))
      M = Mode::AVX2;
    if (Current == SelectWidth) {
      if (M == Mode::Portable || F.hasProfileData())
        return PreservedAnalyses::all();
      M = Mode::SelectWidth;
    }
    bool Changed = false;
    for (auto &BB : F)
      for (auto &I : BB) {
        auto *S = dyn_cast<StoreInst>(&I);
        if (!S || !S->isSimple())
          continue;
        auto *T = dyn_cast<TruncInst>(S->getValueOperand());
        if (!T || !T->hasOneUse() || T->getParent() != &BB ||
            !T->comesBefore(S) || !combine(T, M))
          continue;
        if (M == Mode::SelectWidth) {
          // The vectorizer normally sees i16 arithmetic. A packed result
          // fits twice as many pixels per register. Keep its legality checks
          // and any explicit loop attributes intact.
          auto *L = AM.getResult<LoopAnalysis>(F).getLoopFor(&BB);
          if (!L || L->getNumBlocks() != 1 || L->getLoopLatch() != &BB ||
              L->getLoopID() ||
              AM.getResult<ScalarEvolutionAnalysis>(F)
                      .getSmallConstantTripCount(L) < 128)
            continue;
          addStringMetadataToLoop(L, "llvm.loop.vectorize.width", 32);
          addStringMetadataToLoop(L, "llvm.loop.interleave.count", 1);
        }
        Changed = true;
      }
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};
} // namespace byte_sums
} // namespace
