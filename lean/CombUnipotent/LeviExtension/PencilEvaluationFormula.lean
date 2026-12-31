import CombUnipotent.LeviExtension.PencilEvaluationMap
import CombUnipotent.LeviExtension.PencilEvaluationVector
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap

/-! # Linearity and tensor naturality give the evaluation formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {U W B : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [CommRing B] [Algebra ℂ B] (j : W →ₗ[ℂ] U) (a : U) (D : B ⊗[ℂ] W) (t : B)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] (w : B →ₐ[ℂ] Ω)

/-- Linearity and tensor naturality give the evaluation formula. -/
theorem pencil_evaluation_formula {U W B : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [CommRing B] [Algebra ℂ B]
    (j : W →ₗ[ℂ] U) (a : U) (D : B ⊗[ℂ] W) (t : B) {Ω : Type} [Field Ω]
    [Algebra ℂ Ω] (w : B →ₐ[ℂ] Ω) :
    w.toLinearMap.rTensor U (t ⊗ₜ[ℂ] a + j.lTensor B D) =
      w t • ((1 : Ω) ⊗ₜ[ℂ] a) + j.lTensor Ω (w.toLinearMap.rTensor W D) := by
  rw [map_add, pencil_evaluation_vector, pencil_evaluation_map]

end BMSZ.Theory.LeviExtension.CompactBase
