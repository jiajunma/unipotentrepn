import CombUnipotent.LeviExtension.LaurentSectionTransport
import CombUnipotent.LeviExtension.LaurentSectionExtension
import CombUnipotent.LeviExtension.LaurentShift
import CombUnipotent.LeviExtension.LaurentGeometricInduction

/-! # Base change is conjugate to the Laurent shift -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Base change is conjugate to the Laurent shift. -/
theorem laurent_parameter_conjugate (e : M ≃ₗ[ℂ] (ℤ →₀ F)) (T : End ℂ M)
    (hT : ∀ (i : ℤ) (f : F), T (e.symm (Finsupp.single i f)) = e.symm (Finsupp.single (i + 1) f)) :
    ∀ (x : Ω ⊗[ℂ] M), laurentSectionExtension Ω e (T.baseChange Ω x) =
      (laurentShift Ω (Ω ⊗[ℂ] F)) (laurentSectionExtension Ω e x) := by
  intro x
  let R := (laurentSectionExtension Ω e).toLinearMap.comp (T.baseChange Ω)
  let S := (laurentShift Ω (Ω ⊗[ℂ] F)).comp
    (laurentSectionExtension Ω e).toLinearMap
  have hR : ∀ (z : Ω) (i : ℤ) (v : F),
      R (z ⊗ₜ[ℂ] e.symm (Finsupp.single i v)) =
        S (z ⊗ₜ[ℂ] e.symm (Finsupp.single i v)) := by
    intro z i v
    change laurentSectionExtension Ω e
        (T.baseChange Ω (z ⊗ₜ[ℂ] e.symm (Finsupp.single i v))) =
      laurentShift Ω (Ω ⊗[ℂ] F)
        (laurentSectionExtension Ω e
          (z ⊗ₜ[ℂ] e.symm (Finsupp.single i v)))
    simp only [LinearMap.baseChange_tmul, hT i v, laurent_section_transport]
    simp [laurentShift]
  have hAll := laurent_geometric_induction (Ω := Ω) (e := e) (R := R)
    (S := S) (h := hR)
  exact hAll x

end BMSZ.Theory.LeviExtension.Effective
