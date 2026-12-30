import CombUnipotent.LeviExtension.LaurentSectionExtension

/-! # Pure tensors have the expected Laurent coefficients -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Pure tensors have the expected Laurent coefficients. -/
theorem laurent_section_pure (e : M ≃ₗ[ℂ] (ℤ →₀ F)) (z : Ω) (m : M) (i : ℤ) :
    laurentSectionExtension Ω e (z ⊗ₜ[ℂ] m) i = z ⊗ₜ[ℂ] (e m i) := by
  unfold laurentSectionExtension
  rw [LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, TensorProduct.finsuppRight_apply_tmul_apply]

end BMSZ.Theory.LeviExtension.Effective
