import CombUnipotent.Annihilator.IdealImage

/-! # The ideal acts into the kernel of a cyclic quotient
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall BMSZ.Theory.Annihilator
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] (M : Fibre R) (J : TwoSidedIdeal R)

theorem ideal_to_kernel (N : Fibre R) (p : R →ₗ[ℂ] M.V) (q : R →ₗ[ℂ] N.V)
    (v : M.V) (w : N.V)
    (hp : ∀ a, p a = M.d a v) (hq : ∀ a, q a = N.d a w)
    (hs : Function.Surjective p) (hj : ∀ a ∈ J, ∀ x, N.d a x = 0) :
  idealImage M J ≤ (LinearMap.ker q).map p := by
  unfold idealImage
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, x, rfl⟩
  obtain ⟨b, rfl⟩ := hs x
  refine ⟨a * b, ?_, ?_⟩
  · change q (a * b) = 0
    rw [hq, map_mul, mul_apply_eq_comp]
    exact hj a ha _
  · rw [hp (a * b), hp b, map_mul, mul_apply_eq_comp]

end BMSZ.Counting.Continuation.AV.Composition
