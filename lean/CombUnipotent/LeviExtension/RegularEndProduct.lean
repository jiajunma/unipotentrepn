import CombUnipotent.LeviExtension.MiddlePointMultiply
import CombUnipotent.LeviExtension.RegularPointScalar
import CombUnipotent.LeviExtension.GeometricConjugationMultiply
import CombUnipotent.LeviExtension.RegularPointApply
import CombUnipotent.LeviExtension.RegularPointPost
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularOperatorApply

/-! # Span induction proves regularity and multiplicativity of evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G W Ω : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}


/-- Span induction proves regularity and multiplicativity of evaluation. -/
theorem regular_end_product (χ : A →ₐ[ℂ] Ω) {u v : G → End ℂ W}
    (hu : u ∈ regular A (End ℂ W)) (hv : v ∈ regular A (End ℂ W)) :
    (u * v ∈ regular A (End ℂ W)) ∧
      (regularPointMap χ (End ℂ W) (u * v) =
        regularPointMap χ (End ℂ W) u * regularPointMap χ (End ℂ W) v) := by
  let P := regularPointMap χ (End ℂ W)
  have hu' : u ∈ Submodule.span A
      (Set.range (Function.const G : End ℂ W → G → End ℂ W)) := hu
  have hmain :
      u ∈ regular A (End ℂ W) ∧ u * v ∈ regular A (End ℂ W) ∧
        P (u * v) = P u * P v := by
    refine Submodule.span_induction
      (motive := fun f _ =>
        f ∈ regular A (End ℂ W) ∧ f * v ∈ regular A (End ℂ W) ∧
          P (f * v) = P f * P v)
      ?mem ?zero ?add ?smul hu'
    · rintro f ⟨T, rfl⟩
      have hT : Function.const G T ∈ regular A (End ℂ W) := by
        exact Submodule.subset_span ⟨T, rfl⟩
      have hmid := middle_point_multiply χ T hv
      refine ⟨hT, ?_⟩
      simpa [P] using hmid
    · refine ⟨(regular A (End ℂ W)).zero_mem, ?_, ?_⟩
      · simpa using (regular A (End ℂ W)).zero_mem
      · simp [P]
    · intro x y hx hy ihx ihy
      have hmem : x + y ∈ regular A (End ℂ W) :=
        (regular A (End ℂ W)).add_mem ihx.1 ihy.1
      have hmulmem : (x + y) * v ∈ regular A (End ℂ W) := by
        rw [add_mul]
        exact (regular A (End ℂ W)).add_mem ihx.2.1 ihy.2.1
      refine ⟨hmem, hmulmem, ?_⟩
      calc
        P ((x + y) * v) = P (x * v) + P (y * v) := by
          rw [add_mul, map_add]
        _ = P x * P v + P y * P v := by
          rw [ihx.2.2, ihy.2.2]
        _ = (P x + P y) * P v := (add_mul (P x) (P y) (P v)).symm
        _ = P (x + y) * P v := by
          rw [map_add]
    · intro a f hf ihf
      rcases ihf with ⟨hfS, hfvS, hfeq⟩
      have hscale : (a • f) * v = a • (f * v) := by
        funext g
        exact smul_mul_assoc (a.val g) (f g) (v g)
      refine ⟨(regular A (End ℂ W)).smul_mem a hfS, ?_, ?_⟩
      · rw [hscale]
        exact (regular A (End ℂ W)).smul_mem a hfvS
      · calc
          P ((a • f) * v) = P (a • (f * v)) := by
            rw [hscale]
          _ = χ a • P (f * v) := by
            simpa [P] using (regular_point_scalar χ a hfvS)
          _ = χ a • (P f * P v) := by
            rw [hfeq]
          _ = (χ a • P f) * P v := by
            exact (smul_mul_assoc (χ a) (P f) (P v)).symm
          _ = P (a • f) * P v := by
            have hs : P (a • f) = χ a • P f := by
              simpa [P] using (regular_point_scalar χ a hfS)
            rw [hs]
  exact ⟨hmain.2.1, hmain.2.2⟩

end BMSZ.Theory.LeviExtension.CompactBase
