import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # Restrict the given algebra homomorphism to the complex scalars -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]

/-- Restrict the given algebra homomorphism to the complex scalars. -/
theorem point_lift_agreement [Algebra A B] [Algebra A Ω] [IsScalarTower ℂ A B] [IsScalarTower ℂ A Ω] (ψ : B →ₐ[A] Ω) : ∃ e : B →ₐ[ℂ] Ω, ∀ a : A, e (algebraMap A B a) = algebraMap A Ω a := by
  refine ⟨ψ.restrictScalars ℂ, ?_⟩
  intro a
  exact ψ.commutes a

end BMSZ.Theory.LeviExtension.Effective
