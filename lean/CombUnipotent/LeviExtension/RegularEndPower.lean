import CombUnipotent.LeviExtension.MiddlePointConstant
import CombUnipotent.LeviExtension.RegularEndProduct
import CombUnipotent.LeviExtension.GeometricConjugationMultiply
import CombUnipotent.LeviExtension.RegularPointApply
import CombUnipotent.LeviExtension.RegularPointPost
import CombUnipotent.LeviExtension.RegularPointScalar
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularOperatorApply

/-! # Point evaluation is compatible with every power of a regular endomorphism-valued function -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G W Ω : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}


/-- Point evaluation is compatible with every power of a regular endomorphism-valued function. -/
theorem regular_end_power (χ : A →ₐ[ℂ] Ω) {u : G → End ℂ W}
    (hu : u ∈ regular A (End ℂ W)) (n : ℕ) :
    u ^ n ∈ regular A (End ℂ W) ∧
      regularPointMap χ (End ℂ W) (u ^ n) =
        (regularPointMap χ (End ℂ W) u) ^ n := by
  induction n with
  | zero =>
      simpa only [pow_zero] using (middle_point_constant χ)
  | succ k ih =>
      have hprod := regular_end_product χ ih.1 hu
      constructor
      · rw [pow_succ]
        exact hprod.1
      · calc
          regularPointMap χ (End ℂ W) (u ^ (k + 1)) =
              regularPointMap χ (End ℂ W) (u ^ k * u) := by rw [pow_succ]
          _ = regularPointMap χ (End ℂ W) (u ^ k) *
                regularPointMap χ (End ℂ W) u := hprod.2
          _ = (regularPointMap χ (End ℂ W) u) ^ k *
                regularPointMap χ (End ℂ W) u := by rw [ih.2]
          _ = (regularPointMap χ (End ℂ W) u) ^ (k + 1) := by rw [pow_succ]

end BMSZ.Theory.LeviExtension.CompactBase
