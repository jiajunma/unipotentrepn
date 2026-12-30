import CombUnipotent.LeviExtension.LaurentParameterConjugate
import CombUnipotent.LeviExtension.LaurentShiftValue

/-! # The extended parameter intertwines the base-changed shift with scalar multiplication by c -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- The extended parameter intertwines the base-changed shift with scalar multiplication by c. -/
theorem laurent_extended_parameter_value (e : M ≃ₗ[ℂ] (ℤ →₀ F)) (T : End ℂ M) (hT : ∀ (i : ℤ) (f : F), T (e.symm (Finsupp.single i f)) = e.symm (Finsupp.single (i + 1) f)) (c : Ω) (hc : c ≠ 0) :
    let v : (Ω ⊗[ℂ] M) →ₗ[Ω] (Ω ⊗[ℂ] F) := (laurentSectionValue (Ω ⊗[ℂ] F) c).comp (laurentSectionExtension Ω e).toLinearMap;
    ∀ (x : Ω ⊗[ℂ] M), v (T.baseChange Ω x) = c • v x := by
  dsimp only
  intro x
  change laurentSectionValue (Ω ⊗[ℂ] F) c
      (laurentSectionExtension Ω e (T.baseChange Ω x)) =
    c • laurentSectionValue (Ω ⊗[ℂ] F) c (laurentSectionExtension Ω e x)
  rw [laurent_parameter_conjugate (Ω := Ω) e T hT x]
  exact laurent_shift_value (Ω := Ω) (U := Ω ⊗[ℂ] F) c hc
    (laurentSectionExtension Ω e x)

end BMSZ.Theory.LeviExtension.Effective
