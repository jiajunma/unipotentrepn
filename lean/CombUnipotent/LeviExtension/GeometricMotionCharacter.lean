import CombUnipotent.LeviExtension.GeometricMotionEvaluate
import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointTensor
import CombUnipotent.LeviExtension.TensorRegularLift

/-! # An algebra homomorphism is determined by its values on all elements -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} (T : G → U →ₗ[ℂ] W) (g : G)

/-- An algebra homomorphism is determined by its values on all elements. -/
theorem geometric_motion_character {G : Type} {A : Subalgebra ℂ (G → ℂ)} (g : G) (w : A →ₐ[ℂ] ℂ) (hw : ∀ a : A, w a = a.val g) : w = (Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) g).comp A.val := by
  ext a
  exact hw a

end BMSZ.Theory.LeviExtension.CompactBase
