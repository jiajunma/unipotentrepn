import CombUnipotent.LeviExtension.LaurentScalarConjugate
import CombUnipotent.LeviExtension.LaurentOperatorValue

/-! # Evaluating an extended Laurent section intertwines the base-changed operators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Evaluating an extended Laurent section intertwines the base-changed operators. -/
theorem laurent_extended_scalar_value {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]
    (e : M ≃ₗ[ℂ] (ℤ →₀ F)) (T : End ℂ M) (A : End ℂ F)
    (h : ∀ (i : ℤ) (f : F), T (e.symm (Finsupp.single i f)) = e.symm (Finsupp.single i (A f)))
    (c : Ω) :
    let v := ((laurentSectionValue (Ω ⊗[ℂ] F) c).comp (laurentSectionExtension Ω e).toLinearMap);
    ∀ (x : Ω ⊗[ℂ] M), v (T.baseChange Ω x) = A.baseChange Ω (v x) := by
  dsimp only
  intro x
  change laurentSectionValue (Ω ⊗[ℂ] F) c
      (laurentSectionExtension Ω e (T.baseChange Ω x)) =
    (A.baseChange Ω)
      (laurentSectionValue (Ω ⊗[ℂ] F) c (laurentSectionExtension Ω e x))
  rw [laurent_scalar_conjugate (Ω := Ω) e T A h x]
  exact laurent_operator_value (Ω := Ω) (U := Ω ⊗[ℂ] F) c (A.baseChange Ω)
    (laurentSectionExtension Ω e x)

end BMSZ.Theory.LeviExtension.Effective
