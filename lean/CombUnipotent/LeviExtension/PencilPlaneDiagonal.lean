import CombUnipotent.LeviExtension.PencilPlaneAction
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # The expanded endomorphism sends u to u and v to -v -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (u v : V)

/-- The expanded endomorphism sends u to u and v to -v. -/
theorem pencil_plane_diagonal (he : Q.ε = 1) (hu : Q.B u u = 0) (hv : Q.B v v = 0) (hp : Q.B u v = 1) :
    (((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V) u) = u ∧
      (((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V) v) = -v := by
  have huv : Q.B v u = 1 := by
    rw [Q.B_swap u v, he, hp]
    simp
  constructor
  · rw [pencil_plane_action, huv, hu, one_smul, zero_smul, sub_zero]
  · rw [pencil_plane_action, hv, hp, zero_smul, one_smul, zero_sub]

end BMSZ.Theory.LeviExtension.Effective
