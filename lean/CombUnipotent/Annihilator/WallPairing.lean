import CombUnipotent.Annihilator.Generators
import CombUnipotent.Annihilator.NaturalHighest

/-! # Detection of singular integral roots by the real pairing
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem wall_pairing_test [Fintype R.weyl] (z : B.Weight) (hd : R.DominantWeight z)
    (a : R.positive) (hi : R.integral z a.val) :
  0 ≤ R.pairing a.val z ∧ (R.pairing a.val z = 0 ↔ z (R.coroot a.val) = 0) := by
  obtain ⟨k, hk⟩ := StringOperator.nonnegative_integral _ hi (hd _ a.prop)
  have h := R.pairing_reflect z a (k : ℤ) (by simpa using hk)
  simp only [Int.cast_natCast, R.pairing_comm z a.val] at h
  rcases k with _ | m
  · have hp : R.pairing a.val z = 0 := by
      simpa using h
    have hz : z (R.coroot a.val) = 0 := by
      simpa using hk
    simp [hp, hz]
  · have hm : (0 : ℝ) < (Nat.succ m : ℝ) := by
      exact_mod_cast Nat.succ_pos m
    have hprod : 0 < ((Nat.succ m : ℕ) : ℝ) * R.pairing a.val a.val :=
      mul_pos hm (R.pairing_pos a)
    have hp : 0 < R.pairing a.val z := by
      linarith
    have hp0 : R.pairing a.val z ≠ 0 := by
      linarith
    have hzn : z (R.coroot a.val) ≠ 0 := by
      rw [hk]
      exact_mod_cast Nat.succ_ne_zero m
    exact ⟨hp.le, iff_of_false hp0 hzn⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots
