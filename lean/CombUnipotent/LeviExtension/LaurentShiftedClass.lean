import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointPost
import CombUnipotent.LeviExtension.LaurentGeometricEvaluation
import CombUnipotent.LeviExtension.LaurentEvaluationClass
import CombUnipotent.LeviExtension.LaurentGeometricClass
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.LaurentSectionEvaluation

/-! # The shifted class evaluates to its scalar multiple -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {M : Type} [AddCommGroup M] [Module ℂ M]
    {F : Type} [AddCommGroup F] [Module ℂ F]

/-- The shifted class evaluates to its scalar multiple. -/
theorem laurent_shifted_class
    (χ : A →ₐ[ℂ] Ω) (R : G → End ℂ F) (T : G → End ℂ M)
    (J : M ≃ₗ[ℂ] (ℤ →₀ F))
    (hR : ∀ f : F, (fun g ↦ R g f) ∈ regular A F)
    (h : ∀ (g : G) (i : ℤ) (f : F),
      T g (J.symm (Finsupp.single i f)) = J.symm (Finsupp.single i (R g f)))
    (c z : Ω) (i : ℤ) (f : F) :
    laurentSectionEvaluation Ω J c
        (regularOperator (regularPointMap χ M) T
          (z ⊗ₜ[ℂ] J.symm (Finsupp.single i f))) =
      c ^ i • regularOperator (regularPointMap χ F) R (z ⊗ₜ[ℂ] f) := by
  let L : F →ₗ[ℂ] M :=
    J.symm.toLinearMap.comp (Finsupp.lsingle i)
  have hLf (f' : F) : L f' = J.symm (Finsupp.single i f') := by
    simp [L]
  have hL : ∀ (g : G) (f' : F), T g (L f') = L (R g f') := by
    intro g f'
    rw [hLf f', hLf (R g f')]
    exact h g i f'
  have hgeo :
      regularOperator (regularPointMap χ M) T (z ⊗ₜ[ℂ] L f) =
        L.baseChange Ω
          (regularOperator (regularPointMap χ F) R (z ⊗ₜ[ℂ] f)) :=
    laurent_geometric_class χ R T L hR hL z f
  rw [← hLf f, hgeo]
  exact laurent_evaluation_class J c i _

end BMSZ.Theory.LeviExtension.CompactBase
