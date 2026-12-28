import CombUnipotent.Theory.MixedBoundColumnsCost

/-! # A weighted dominance inequality for both classical centralizer formulas -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical
open Orbit

variable {a b l : ℕ} {xs ys : DualPart} {o : Bool}


theorem cost_step (o : Bool) (xs : DualPart) :
    cost o xs = term o (first xs) + cost (!o) xs.tail := by
  cases xs
  · change 0 = term o 0 + 0
    rw [term_zero,zero_add]
  rfl

theorem tail_ranks (h : ∀ i, ranks xs i ≤ ranks (b::ys) i) :
    ∀ i, ranks xs.tail i ≤ ranks ys i := by
  intro i
  simpa only [ranks,← List.drop_one,List.drop_drop,add_comm (1:ℕ)] using
    (show ranks xs (i+1) ≤ ranks ys i from h (i+1))

theorem loss (o : Bool) (hs : ys.SortedGE) (h : ∀ i, ranks xs i ≤ ranks ys i) :
    cost o ys - cost o xs ≤ 2 * (first ys : ℤ) * ((ys.sum:ℤ) - xs.sum) := by
  induction ys generalizing xs o with
  | nil =>
    change 0 - cost o xs ≤ 2 * (0:ℤ) * _
    rw [mul_zero,zero_mul]
    exact sub_nonpos.mpr (cost_nonneg _ _)
  | cons b ys ih =>
    obtain ⟨ht,hy⟩ := sorted_cons.mp hs
    have hr := tail_ranks h
    have he := ih (!o) hy hr
    have hm : 2 * (first ys : ℤ) * ((ys.sum:ℤ) - xs.tail.sum) ≤
        2 * (b:ℤ) * ((ys.sum:ℤ) - xs.tail.sum) := by
      have hd : xs.tail.sum ≤ ys.sum := hr 0
      exact mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hk := term_compare o (first xs) b
    rw [cost,cost_step o xs,sum_split xs,List.sum_cons,Nat.cast_add,Nat.cast_add]
    change _ ≤ 2 * (b:ℤ) * _
    linarith

theorem dominates (o : Bool) (hs : ys.SortedGE)
    (h : ∀ i, ranks xs i ≤ ranks ys i) (he : xs.sum = ys.sum) :
    cost o ys ≤ cost o xs := by
  have t := loss o hs h
  rw [he,sub_self,mul_zero] at t
  exact sub_nonpos.mp t

end BMSZ.Theory.MixedBound
