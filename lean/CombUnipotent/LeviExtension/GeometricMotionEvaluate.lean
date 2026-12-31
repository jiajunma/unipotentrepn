import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointTensor
import CombUnipotent.LeviExtension.TensorRegularLift

/-! # Evaluation of the subalgebra character is pointwise evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} (T : G → U →ₗ[ℂ] W) (g : G)

/-- Evaluation of the subalgebra character is pointwise evaluation. -/
theorem geometric_motion_evaluate {G : Type} {A : Subalgebra ℂ (G → ℂ)} (g : G) (a : A) : ((Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) g).comp A.val) a = a.val g := by
  rfl

end BMSZ.Theory.LeviExtension.CompactBase
