import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # Expand the endomorphism action on a vector -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (u v : V)

/-- Expand the endomorphism action on a vector. -/
theorem pencil_plane_action : ∀ x : V, (((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V)) x = Q.B v x • u - Q.B u x • v := by
  intro x
  simp only [LinearMap.sub_apply, LinearMap.smulRight_apply]

end BMSZ.Theory.LeviExtension.Effective
