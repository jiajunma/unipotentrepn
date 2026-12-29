import CombUnipotent.Annihilator.WallStabilizer
import CombUnipotent.Annihilator.IncidentBase
import CombUnipotent.Annihilator.WallSeparation

/-! # Normalized mirror systems at arbitrary complex weights
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem incident_system (z : B.Weight) :
    ∃ S : WallSystem B.Weight (R.positive × ℤ), S.act = R.mirror ∧
      (∀ a, 0 ≤ S.val a z) ∧ (∀ a, S.val a z = 0 ↔ R.wallForm a z = 0) := by
  obtain ⟨t, o, ho, hz, hzero⟩ := R.incident_base z
  choose c u hu htrans hconj using R.wallValue_transport t
  let S : WallSystem B.Weight (R.positive × ℤ) := {
    base := o
    val := fun a x ↦ R.wallValue t a x / R.wallValue t a o
    act := R.mirror
    pull := c
    unit := fun a ↦ div_self (ho a)
    separate := R.separate_walls t o ho
    twice := R.mirror_twice
    neg := by
      intro a x
      rw [R.wallValue_neg, neg_div]
    change := by
      intro a b x
      obtain ⟨m, hm⟩ := R.wallValue_change t a b
      rw [hm, hm]
      exact RealWall.normal_change _ _ _ _ _ (ho a) (ho b)
    regular := by
      intro a b
      rw [htrans]
      exact div_ne_zero (mul_ne_zero (hu a b) (ho _)) (ho b)
    transport := by
      intro a b x
      rw [htrans, htrans]
      exact RealWall.normal_transport _ _ _ _ (ho (c a b)) (ho b)
    conjugate := hconj
    finite := R.wallValue_finite t o
  }
  exact ⟨S, rfl, hz, hzero⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots
