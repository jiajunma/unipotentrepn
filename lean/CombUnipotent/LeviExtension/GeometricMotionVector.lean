import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointTensor
import CombUnipotent.LeviExtension.TensorRegularLift

/-! # Applying lid reduces the goal to one_smul -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} (T : G → U →ₗ[ℂ] W) (g : G)

/-- Applying lid reduces the goal to one_smul. -/
theorem geometric_motion_vector (t : A ⊗[ℂ] U) : ((Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) g).comp A.val).toLinearMap.rTensor U t = (1 : ℂ) ⊗ₜ[ℂ] tensorFunctions A U t g := by
  apply (TensorProduct.lid ℂ U).injective
  rw [TensorProduct.lid_tmul, one_smul]
  rfl

end BMSZ.Theory.LeviExtension.CompactBase
