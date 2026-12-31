import CombUnipotent.LeviExtension.PencilPlaneAction
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # The expanded endomorphism vanishes at x -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (u v : V)

/-- The expanded endomorphism vanishes at x. -/
theorem pencil_plane_kernel (x : V) (hx : Q.B u x = 0) (hy : Q.B v x = 0) :
    ((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V) x = 0 := by
  simp [LinearMap.sub_apply, LinearMap.smulRight_apply, hx, hy]

end BMSZ.Theory.LeviExtension.Effective
