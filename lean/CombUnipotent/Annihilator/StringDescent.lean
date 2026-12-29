import CombUnipotent.Annihilator.RootStringWeight
import Mathlib.Tactic.Ring

/-! # A strictly smaller weight below the top of a string
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

theorem descending_weight_lt (z a : ℂ) (ha : 1 ≤ a.re) (m : ℕ) :
  (z - ((m : ℂ) + 1) * a).re < z.re := by
  have hp : 0 < ((m : ℝ) + 1) * a.re :=
    mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
      (zero_lt_one.trans_le ha)
  rw [Complex.sub_re]
  apply sub_lt_self
  simpa only [Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
    Complex.add_im, Complex.natCast_im, Complex.one_im, zero_add, zero_mul,
    sub_zero] using hp

end BMSZ.Counting.Continuation.AV.StringOperator
