import CombUnipotent.Annihilator.Dominance

/-! # Strict decrease below an extremal weight

In a regular dominant integral direction every nonempty
sum of positive roots has strictly positive pairing.
-/

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots) [Fintype R.weyl]

theorem pairing_drop {q : B.Weight} (hi : q ∈ R.weightGroup)
    (hr : R.RegularWeight q) (hd : R.DominantWeight q)
    (x : B.Weight) (l : List R.positive) (hl : l ≠ []) :
    R.pairing x q < R.pairing (x + (l.map Subtype.val).sum) q := by
  induction l generalizing x with
  | nil => exact (hl rfl).elim
  | cons a s ih =>
    have step : R.pairing x q < R.pairing (x + a.val) q := by
      have e := R.pairing_sub (x + a.val) q a.val 1
      simp only [Int.cast_one, one_smul, add_sub_cancel_right, one_mul] at e
      rw [e]
      exact sub_lt_self _ (R.pairing_dom hi hr hd a)
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    by_cases hs : s = []
    · simpa [hs] using step
    exact step.trans (ih _ hs)

end BMSZ.Counting.Continuation.AV.Flag.Roots
