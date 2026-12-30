import CombUnipotent.LeviExtension.LaurentSectionExtension
import CombUnipotent.LeviExtension.LaurentSectionValue

/-! # Evaluation of extended sections in their Laurent coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Evaluation of extended sections in their Laurent coordinates. -/
def laurentSectionEvaluation (e : M ≃ₗ[ℂ] (ℤ →₀ F)) (c : Ω) :
    (Ω ⊗[ℂ] M) →ₗ[Ω] (Ω ⊗[ℂ] F) :=
  (laurentSectionValue (Ω ⊗[ℂ] F) c).comp
    (laurentSectionExtension Ω e).toLinearMap

end BMSZ.Theory.LeviExtension.Effective
