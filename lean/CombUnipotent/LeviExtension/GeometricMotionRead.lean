import CombUnipotent.LeviExtension.GeometricMotionPoint
import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointTensor
import CombUnipotent.LeviExtension.TensorRegularLift

/-! # The pointwise geometric motion identity follows by scalar simplification -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} (T : G → U →ₗ[ℂ] W) (g : G)

/-- The pointwise geometric motion identity follows by scalar simplification. -/
theorem geometric_motion_read (u : U) (hu : (fun h : G ↦ T h u) ∈ regular A W) :
    regularOperator (regularPointMap ((Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) g).comp A.val) W) T
        ((1 : ℂ) ⊗ₜ[ℂ] u) =
      (1 : ℂ) ⊗ₜ[ℂ] T g u := by
  rw [regular_operator_apply, one_smul]
  exact geometric_motion_point g (fun h : G ↦ T h u) hu

end BMSZ.Theory.LeviExtension.CompactBase
