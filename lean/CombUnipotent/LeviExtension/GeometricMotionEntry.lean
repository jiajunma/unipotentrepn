import CombUnipotent.LeviExtension.GeometricMotionValue
import CombUnipotent.LeviExtension.GeometricMotionAction
import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.RegularPointTensor

/-! # Scalar transport through the tensor and operator formulas -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G U W B : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [CommRing B] [Algebra ℂ B] {A : Subalgebra ℂ (G → ℂ)}
    (i : A →ₐ[ℂ] B) (T : G → U →ₗ[ℂ] W)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] (w : B →ₐ[ℂ] Ω)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Scalar transport through the tensor and operator formulas. -/
theorem geometric_motion_entry (b : B) (u : U) :
    w.toLinearMap.rTensor W
        (b • i.toLinearMap.rTensor W
          ((tensorFunctions A W).leftInverse (fun g ↦ T g u))) =
      regularOperator (regularPointMap (w.comp i) W) T
        (w.toLinearMap.rTensor U (b ⊗ₜ[ℂ] u)) := by
  have hU : w.toLinearMap.rTensor U (b ⊗ₜ[ℂ] u) = (w b) ⊗ₜ[ℂ] u := by
    simp
  rw [geometric_motion_action, geometric_motion_value, hU, regular_operator_apply]

end BMSZ.Theory.LeviExtension.CompactBase
