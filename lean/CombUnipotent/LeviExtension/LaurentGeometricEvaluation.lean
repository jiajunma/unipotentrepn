import CombUnipotent.LeviExtension.LaurentSectionPure
import CombUnipotent.LeviExtension.LaurentSectionEvaluation

/-! # Evaluation on a single Laurent tensor reduces to its coefficient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Evaluation on a single Laurent tensor reduces to its coefficient. -/
theorem laurent_geometric_evaluation (J : M ≃ₗ[ℂ] (ℤ →₀ F)) (c z : Ω) (i : ℤ) (f : F) :
    laurentSectionEvaluation Ω J c (z ⊗ₜ[ℂ] J.symm (Finsupp.single i f)) =
      (c ^ i) • (z ⊗ₜ[ℂ] f) := by
  classical
  let m₀ : M := J.symm (Finsupp.single i f)
  let u : Ω ⊗[ℂ] F := z ⊗ₜ[ℂ] f
  let S : ℤ →₀ (Ω ⊗[ℂ] F) :=
    laurentSectionExtension Ω J (z ⊗ₜ[ℂ] m₀)
  have hm₀ : J m₀ = Finsupp.single i f := by
    simp [m₀]
  have hS : S = Finsupp.single i u := by
    apply Finsupp.ext
    intro j
    have hcoord : S j = z ⊗ₜ[ℂ] (J m₀ j) := by
      exact laurent_section_pure (Ω := Ω) J z m₀ j
    rw [hcoord, hm₀]
    by_cases h : j = i
    · subst j
      simp [u]
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']
  change laurentSectionValue (Ω ⊗[ℂ] F) c S = (c ^ i) • u
  rw [hS]
  simp [laurentSectionValue, u, Finsupp.lsum_single]

end BMSZ.Theory.LeviExtension.Effective
