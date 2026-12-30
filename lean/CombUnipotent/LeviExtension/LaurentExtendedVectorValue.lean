import CombUnipotent.LeviExtension.LaurentSectionExtension
import CombUnipotent.LeviExtension.LaurentEvaluatedOnto

/-! # Scalar-extended Laurent evaluation is surjective for every parameter -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Scalar-extended Laurent evaluation is surjective for every parameter. -/
theorem laurent_extended_vector_value (e : M ≃ₗ[ℂ] (ℤ →₀ F)) (c : Ω) :
    Function.Surjective ((laurentSectionValue (Ω ⊗[ℂ] F) c).comp (laurentSectionExtension Ω e).toLinearMap) := by
  exact laurent_evaluated_onto (laurentSectionExtension Ω e) c

end BMSZ.Theory.LeviExtension.Effective
