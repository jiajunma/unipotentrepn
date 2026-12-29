import CombUnipotent.Annihilator.PairingLength
import CombUnipotent.Annihilator.Generators

/-! # Testing nonnegativity along an integral ray
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

theorem slope_nonnegative {a b : ℝ} (h : ∀ n : ℕ, 0 ≤ a + (n : ℝ) * b) :
  0 ≤ b := by
  by_contra hneg
  have hb : b < 0 := lt_of_not_ge hneg
  obtain ⟨n, hn⟩ := exists_nat_gt (a / (-b))
  have ha := (div_lt_iff₀ (neg_pos.mpr hb)).mp hn
  rw [mul_neg] at ha
  linarith [h n]

variable {D : LieData} {B : Flag D} (R : B.Roots) [Fintype R.weyl]

theorem pairing_nsmul_left (n : ℕ) (y x : B.Weight) :
  R.pairing (n • y) x = (n : ℝ) * R.pairing y x := by
  induction n with
  | zero => simp [Flag.Roots.pairing]
  | succ n ih =>
    rw [succ_nsmul, R.pairing_add, ih, Nat.cast_succ, add_mul, one_mul]

end BMSZ.Counting.Continuation.AV.Flag.Roots
