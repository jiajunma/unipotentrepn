import CombUnipotent.Analysis.StarClosurePi

/-! # A finite splitting on completed tensors -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.FullBound
open Analysis
open CompletedTensor
open scoped Classical

variable {I E X : Type} [Fintype I] {Y : I → Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] [∀ i, TopologicalSpace (Y i)]

theorem partition (i : ∀ j, Y j →L[ℂ] X) (r : ∀ j, X →L[ℂ] Y j)
    (h : ∀ x, ∑ j, i j (r j x) = x) (z : CompletedTensor E X) :
    ∑ j, map (ContinuousLinearMap.id ℂ E) (i j) (map (ContinuousLinearMap.id ℂ E) (r j) z) =
      z := by
  let a := ContinuousLinearMap.id ℂ E
  let L := ∑ j, (map a (i j)).comp (map a (r j))
  have e : L = ContinuousLinearMap.id ℂ _ := by
    apply CompletedTensor.ext
    intro x y
    have ht : ∑ j, pureTensor x (i j (r j y)) = pureTensor x y := by
      change ∑ j, CompletedTensor.pure x (i j (r j y)) = CompletedTensor.pure x y
      rw [← map_sum,h]
    simpa [L,a] using ht
  simpa [L,a] using DFunLike.congr_fun e z

end BMSZ.Theory.GoodIntegral.FullBound
