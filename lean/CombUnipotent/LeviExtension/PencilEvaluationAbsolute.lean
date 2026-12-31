import CombUnipotent.LeviExtension.PencilEvaluationFormula
import CombUnipotent.LeviExtension.PencilEvaluationBase
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap

/-! # Evaluate the pencil tensor at a complex point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {U W B : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [CommRing B] [Algebra ℂ B] (j : W →ₗ[ℂ] U) (a : U) (D : B ⊗[ℂ] W) (t : B)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] (w : B →ₐ[ℂ] Ω)

/-- Evaluate the pencil tensor at a complex point. -/
theorem pencil_evaluation_absolute (v : W) (z : B →ₐ[ℂ] ℂ) (h : z.toLinearMap.rTensor W D = (1 : ℂ) ⊗ₜ[ℂ] v) : z.toLinearMap.rTensor U (t ⊗ₜ[ℂ] a + j.lTensor B D) = (1 : ℂ) ⊗ₜ[ℂ] (z t • a + j v) := by
  rw [pencil_evaluation_formula j a D t z, h]
  exact pencil_evaluation_base j a v (z t)

end BMSZ.Theory.LeviExtension.CompactBase
