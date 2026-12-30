import CombUnipotent.LeviExtension.LaurentExtendedVectorValue
import CombUnipotent.LeviExtension.LaurentSectionEvaluation

/-! # Composition preserves surjectivity for Laurent section evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Composition preserves surjectivity for Laurent section evaluation. -/
theorem laurent_geometric_onto {Z : Type} [AddCommGroup Z] [Module Ω Z]
    (e : M ≃ₗ[ℂ] (ℤ →₀ F)) (c : Ω) (f : (Ω ⊗[ℂ] F) →ₗ[Ω] Z)
    (hf : Function.Surjective f) :
    Function.Surjective (f.comp (laurentSectionEvaluation Ω e c)) := by
  have hL : Function.Surjective (laurentSectionEvaluation Ω e c) :=
    laurent_extended_vector_value Ω e c
  intro z
  obtain ⟨x, hx⟩ := hf z
  obtain ⟨y, hy⟩ := hL x
  refine ⟨y, ?_⟩
  change f (laurentSectionEvaluation Ω e c y) = z
  rw [hy, hx]

end BMSZ.Theory.LeviExtension.Effective
