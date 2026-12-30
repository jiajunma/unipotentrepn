import CombUnipotent.LeviExtension.LaurentSectionExtension

/-! # Transporting a single supported vector gives the corresponding single output -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Transporting a single supported vector gives the corresponding single output. -/
theorem laurent_section_transport (e : M ≃ₗ[ℂ] (ℤ →₀ F)) (z : Ω) (i : ℤ) (x : F) :
    laurentSectionExtension Ω e (z ⊗ₜ[ℂ] e.symm (Finsupp.single i x)) = Finsupp.single i (z ⊗ₜ[ℂ] x) := by
  simp [laurentSectionExtension, TensorProduct.finsuppRight_tmul_single]

end BMSZ.Theory.LeviExtension.Effective
