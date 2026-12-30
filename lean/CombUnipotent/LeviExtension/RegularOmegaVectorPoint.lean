import CombUnipotent.LeviExtension.RegularOmegaVector
import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularOmegaPoint
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap

/-! # Tensor induction reduces the point formula to the pure-tensor case -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {M : Type} [AddCommGroup M] [Module ℂ M]

/-- Tensor induction reduces the point formula to the pure-tensor case. -/
theorem regular_omega_vector_point (χ : A →ₐ[ℂ] Ω) (T : G → End ℂ M)
    (hT : ∀ m : M, (fun g ↦ T g m) ∈ regular A M) (x : Ω ⊗[ℂ] M) :
    regularOmegaPoint χ (Ω ⊗[ℂ] M) (fun g ↦ (T g).baseChange Ω x) =
      (regularOperator (regularPointMap χ M) T) x := by
  induction x using TensorProduct.induction_on with
  | zero =>
      have hzero :
          (fun g ↦ (T g).baseChange Ω (0 : Ω ⊗[ℂ] M)) =
            (0 : G → Ω ⊗[ℂ] M) := by
        funext g
        simp
      rw [hzero, map_zero, map_zero]
  | add y z hy hz =>
      have hadd :
          (fun g ↦ (T g).baseChange Ω (y + z)) =
            (fun g ↦ (T g).baseChange Ω y) +
              (fun g ↦ (T g).baseChange Ω z) := by
        funext g
        simp
      rw [hadd, map_add, hy, hz, map_add]
  | tmul a u =>
      exact regular_omega_vector χ T hT a u

end BMSZ.Theory.LeviExtension.CompactBase
