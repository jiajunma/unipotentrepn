import CombUnipotent.LeviExtension.RegularOmegaTranslate
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularOmegaPoint

/-! # Pointwise vanishing makes the regular evaluation vanish -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {M : Type} [AddCommGroup M] [Module ℂ M]
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [Module Ω Z] [IsScalarTower ℂ Ω Z]

/-- Pointwise vanishing makes the regular evaluation vanish. -/
theorem regular_omega_parameter
    (χ : A →ₐ[ℂ] Ω) (T : G → End ℂ M)
    (hT : ∀ m : M, (fun g ↦ T g m) ∈ Effective.regular A M)
    (q : (Ω ⊗[ℂ] M) →ₗ[Ω] Z) (z : Ω ⊗[ℂ] M)
    (hzero : ∀ g, q ((T g).baseChange Ω z) = 0) :
    q ((regularOperator (regularPointMap χ M) T) z) = 0 := by
  have hfun : (fun g ↦ q ((T g).baseChange Ω z)) = (0 : G → Z) := by
    funext g
    exact hzero g
  have hEval : regularOmegaPoint χ Z (fun g ↦ q ((T g).baseChange Ω z)) = 0 := by
    rw [hfun, map_zero]
  exact (regular_omega_translate χ T hT z q).symm.trans hEval

end BMSZ.Theory.LeviExtension.CompactBase
