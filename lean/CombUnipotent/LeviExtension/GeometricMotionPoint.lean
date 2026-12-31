import CombUnipotent.LeviExtension.GeometricMotionVector
import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointTensor
import CombUnipotent.LeviExtension.TensorRegularLift

/-! # Evaluate a regular vector function at the given point character -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} (T : G → U →ₗ[ℂ] W) (g : G)

/-- Evaluate a regular vector function at the given point character. -/
theorem geometric_motion_point (F : G → U) (hF : F ∈ regular A U) :
    regularPointMap ((Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) g).comp A.val) U F =
      (1 : ℂ) ⊗ₜ[ℂ] F g := by
  obtain ⟨t, ht⟩ := tensor_regular_lift hF
  rw [← ht, regular_point_tensor]
  exact geometric_motion_vector (g := g) t

end BMSZ.Theory.LeviExtension.CompactBase
