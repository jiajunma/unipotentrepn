import CombUnipotent.LeviExtension.RegularOmegaLinear
import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularOmegaPoint
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap

/-! # The base-changed regular evaluation agrees with the regular operator on the pure tensor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {M : Type} [AddCommGroup M] [Module ℂ M]

/-- The base-changed regular evaluation agrees with the regular operator on the pure tensor. -/
theorem regular_omega_vector (χ : A →ₐ[ℂ] Ω) (T : G → End ℂ M)
    (hT : ∀ m : M, (fun g ↦ T g m) ∈ regular A M) (z : Ω) (m : M) :
    regularOmegaPoint χ (Ω ⊗[ℂ] M)
      (fun g ↦ (T g).baseChange Ω (z ⊗ₜ[ℂ] m)) =
      regularOperator (regularPointMap χ M) T (z ⊗ₜ[ℂ] m) := by
  let L : M →ₗ[ℂ] Ω ⊗[ℂ] M := TensorProduct.mk ℂ Ω M z
  let y : G → M := fun g ↦ T g m
  have hy : y ∈ regular A M := by
    simpa [y] using hT m
  have hfun : (fun g ↦ (T g).baseChange Ω (z ⊗ₜ[ℂ] m)) =
      (fun g ↦ L (y g)) := by
    funext g
    simp [L, y]
  have haux (r' : Ω ⊗[ℂ] M) : L.liftBaseChange Ω r' = z • r' := by
    induction r' using TensorProduct.induction_on with
    | zero => simp
    | tmul a u =>
      change a • (z ⊗ₜ[ℂ] u) = z • (a ⊗ₜ[ℂ] u)
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      simp [smul_eq_mul, mul_comm]
    | add x x' hx hx' =>
      simp [hx, hx', smul_add]
  calc
    _ = L.liftBaseChange Ω (regularPointMap χ M y) := by
      rw [hfun, regular_omega_linear χ hy L]
    _ = z • regularPointMap χ M y := haux _
    _ = z • regularPointMap χ M (fun g ↦ T g m) := by rfl
    _ = _ := (regular_operator_apply (regularPointMap χ M) T z m).symm

end BMSZ.Theory.LeviExtension.CompactBase
