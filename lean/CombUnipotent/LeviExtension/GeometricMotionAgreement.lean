import CombUnipotent.LeviExtension.GeometricMotionRead
import CombUnipotent.LeviExtension.GeometricMotionCharacter
import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointTensor
import CombUnipotent.LeviExtension.TensorRegularLift

/-! # Agreement of characters reduces to the evaluation-character read-off -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} (T : G → U →ₗ[ℂ] W) (g : G)

/-- Agreement of characters reduces to the evaluation-character read-off. -/
theorem geometric_motion_agreement (w : A →ₐ[ℂ] ℂ) (hw : ∀ a : A, w a = a.val g) (u : U)
    (hu : (fun h : G ↦ T h u) ∈ regular A W) :
    regularOperator (regularPointMap w W) T ((1 : ℂ) ⊗ₜ[ℂ] u) = (1 : ℂ) ⊗ₜ[ℂ] T g u := by
  have hwev : w = (Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) g).comp A.val :=
    geometric_motion_character g w hw
  rw [hwev]
  exact geometric_motion_read (T := T) (g := g) u hu

end BMSZ.Theory.LeviExtension.CompactBase
