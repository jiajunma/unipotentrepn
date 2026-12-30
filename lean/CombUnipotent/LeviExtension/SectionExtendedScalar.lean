import CombUnipotent.LeviExtension.StableResidualRegular

/-! # Base-changed scalar equivariance holds by tensor induction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Base-changed scalar equivariance holds by tensor induction. -/
theorem section_extended_scalar (e : M →ₗ[ℂ] F) (R : End ℂ M) (a : ℂ)
    (h : ∀ x : M, e (R x) = a • e x) :
    ∀ u : Ω ⊗[ℂ] M, e.baseChange Ω (R.baseChange Ω u) = a • e.baseChange Ω u := by
  intro u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul s x =>
      simp only [LinearMap.baseChange_tmul, h, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul]
  | add u v ihu ihv =>
      simp only [map_add, ihu, ihv, smul_add]

end BMSZ.Theory.LeviExtension.Effective
