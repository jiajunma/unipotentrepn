import CombUnipotent.LeviExtension.LaurentParameterConjugate
import CombUnipotent.LeviExtension.LaurentEvaluatedKernel

/-! # Conjugate the base-changed shift to identify its kernel -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Conjugate the base-changed shift to identify its kernel. -/
theorem laurent_extended_parameter_kernel
    (e : M ≃ₗ[ℂ] (ℤ →₀ F)) (T : End ℂ M)
    (hT : ∀ (i : ℤ) (f : F), T (e.symm (Finsupp.single i f)) = e.symm (Finsupp.single (i + 1) f))
    (c : Ω) (hc : c ≠ 0) :
    LinearMap.ker ((laurentSectionValue (Ω ⊗[ℂ] F) c).comp (laurentSectionExtension Ω e).toLinearMap) =
      LinearMap.range (T.baseChange Ω - c • (LinearMap.id : End Ω (Ω ⊗[ℂ] M))) := by
  apply laurent_evaluated_kernel (Ω := Ω) (E := laurentSectionExtension Ω e)
    (T := T.baseChange Ω) (c := c) (hc := hc)
  exact laurent_parameter_conjugate (Ω := Ω) (e := e) (T := T) (hT := hT)

end BMSZ.Theory.LeviExtension.Effective
