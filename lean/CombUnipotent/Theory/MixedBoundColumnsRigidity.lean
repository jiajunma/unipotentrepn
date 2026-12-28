import CombUnipotent.Theory.MixedBoundColumnsStrict

/-! # Recovery of every rank at equal dimension -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical
open Orbit

variable {a b l : ℕ} {xs ys : DualPart} {o : Bool}


theorem rigid (hs : ys.SortedGE) (h : ∀ i, ranks xs i ≤ ranks ys i)
    (he : xs.sum = ys.sum) (hx : EvenRanks o (ranks xs)) (hy : EvenRanks o (ranks ys))
    (hc : cost o xs ≤ cost o ys) : ∀ i, ranks xs i = ranks ys i := by
  induction ys generalizing xs o with
  | nil =>
    intro i
    have ht := h i
    rw [ranks_nil] at ht ⊢
    exact Nat.eq_zero_of_le_zero ht
  | cons b ys ih =>
    have hh := header hs h he hx hy hc
    have ht : xs.tail.sum = ys.sum := by
      rw [sum_split xs,hh,List.sum_cons] at he
      exact Nat.add_left_cancel he
    rw [cost,cost_step o xs,hh] at hc
    have hu := ih (sorted_cons.mp hs).2 (tail_ranks h) ht (tail_even hx) (tail_even hy)
      (le_of_add_le_add_left hc)
    rintro (_|i)
    · exact he
    rw [ranks_cons]
    simpa only [ranks,← List.drop_one,List.drop_drop,add_comm (1:ℕ)] using
      (show ranks xs.tail i = ranks ys i from hu i)

end BMSZ.Theory.MixedBound
