import CombUnipotent.LeviExtension.LaurentExtendedParameterValue
import CombUnipotent.LeviExtension.LaurentSectionEvaluation

/-! # The residual expression vanishes after Laurent section evaluation and postcomposition -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- The residual expression vanishes after Laurent section evaluation and postcomposition. -/
theorem section_parameter_residual {Z : Type} [AddCommGroup Z] [Module Ω Z] (e : M ≃ₗ[ℂ] (ℤ →₀ F)) (T : End ℂ M) (hT : ∀ (i : ℤ) (a : F), T (e.symm (Finsupp.single i a)) = e.symm (Finsupp.single (i + 1) a)) (c : Ω) (hc : c ≠ 0) (f : (Ω ⊗[ℂ] F) →ₗ[Ω] Z) : ∀ (x : Ω ⊗[ℂ] M), (f.comp (laurentSectionEvaluation Ω e c)) (T.baseChange Ω x - c • x) = 0 := by
  intro x
  have h_eval : ∀ y : Ω ⊗[ℂ] M,
      (laurentSectionEvaluation Ω e c) (T.baseChange Ω y) =
        c • (laurentSectionEvaluation Ω e c) y := by
    simpa only [laurentSectionEvaluation] using
      (laurent_extended_parameter_value Ω e T hT c hc)
  have hx : (laurentSectionEvaluation Ω e c)
      (T.baseChange Ω x - c • x) = 0 := by
    rw [map_sub, map_smul, h_eval x, sub_self]
  change f ((laurentSectionEvaluation Ω e c)
    (T.baseChange Ω x - c • x)) = 0
  rw [hx, map_zero]

end BMSZ.Theory.LeviExtension.Effective
