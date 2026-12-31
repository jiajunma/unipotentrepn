import CombUnipotent.LeviExtension.PencilPlaneAction
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # Linearity of T annihilates the pencil action -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- Linearity of T annihilates the pencil action. -/
theorem pencil_short_left (hu : T u = 0) (hv : T v = 0) : ∀ x : V, T (((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V) x) = 0 := by
  intro x
  rw [pencil_plane_action u v x]
  simp [hu, hv]

end BMSZ.Theory.LeviExtension.Effective
