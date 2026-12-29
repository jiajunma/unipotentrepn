import CombUnipotent.Annihilator.IdealImage

/-! # The image of the ideal is invariant
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall BMSZ.Theory.Annihilator
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] (M : Fibre R) (J : TwoSidedIdeal R)

theorem ideal_stable (b : R) (w : M.V) (hw : w ∈ idealImage M J) :
  M.d b w ∈ idealImage M J := by
  let W := idealImage M J
  have hle : W ≤ W.comap (M.d b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, x, rfl⟩
    change M.d b (M.d a x) ∈ W
    apply Submodule.subset_span
    refine ⟨b * a, J.mul_mem_left b a ha, x, ?_⟩
    rw [map_mul, mul_apply_eq_comp]
  exact hle hw

end BMSZ.Counting.Continuation.AV.Composition
