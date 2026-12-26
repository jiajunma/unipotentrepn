import CombUnipotent.Cell.Factors

/-! # The endpoint degree test is well-defined on unordered pairs -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

theorem evenSum (hb : b.full = false) (P : Pair) (f : ℤ → ℤ) (n : ℕ) :
    ∑ i ∈ range (2*n), f (b.score P.swap i) = ∑ i ∈ range (2*n), f (b.score P i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hl : 2*n = b.left n := by simp [Board.left,hb]
    have hr : 2*n+1 = b.right n := by simp [Board.right,hb]
    rw [show 2*(n+1) = 2*n+1+1 by omega,sum_range_succ,sum_range_succ,
      sum_range_succ,sum_range_succ,ih]
    have h1 : b.score P.swap (2*n) = b.score P (2*n+1) := by
      rw [hr,hl,Board.score_left,Board.score_right,hb]
      simp
    have h2 : b.score P.swap (2*n+1) = b.score P (2*n) := by
      rw [hr,hl,Board.score_left,Board.score_right,hb]
      simp
    rw [h1,h2,add_right_comm]

theorem sum_score (hb : b.full = false) (P : Pair) (f : ℤ → ℤ) (n : ℕ)
    (hn : 2*(P.1.rowLen 0+P.2.rowLen 0) ≤ n) :
    ∑ i ∈ range n, f (b.score P.swap i) = ∑ i ∈ range n, f (b.score P i) := by
  obtain ⟨k,hk⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2,by omega⟩
  rcases hk with rfl|rfl
  · exact evenSum hb P f k
  have ht : FitsIn P k := by unfold FitsIn; omega
  have hu : FitsIn P.swap k := ⟨ht.2,ht.1⟩
  rw [sum_range_succ,sum_range_succ,evenSum hb P f k,Board.score,Board.score,
    flat_padded b ht le_rfl,flat_padded b hu le_rfl]

theorem twice_swap (hb : b.full = false) (P : Pair) (n : ℕ)
    (hn : 2*(P.1.rowLen 0+P.2.rowLen 0) ≤ n) :
    twice (range n) (b.score P.swap) = twice (range n) (b.score P) := by
  unfold twice
  refine congrArg₂ (· - ·) ?_ (sum_score hb P id n hn)
  have h := sum_score hb P (fun x ↦ ∑ j ∈ range n, min x (b.score P.swap j)) n hn
  refine h.trans (sum_congr rfl fun i _ ↦ ?_)
  exact sum_score hb P (min (b.score P i)) n hn

theorem accept_swap (hb : b.full = false) (P : Pair) :
    Accepted b m N P.swap ↔ Accepted b m N P := by
  constructor <;> rintro ⟨a,ha⟩ <;>
    refine ⟨a + 2*(P.1.rowLen 0+P.2.rowLen 0),fun n hn ↦ ?_⟩
  · have he := ha n (by omega)
    rw [gap,twice_swap hb _ _ (by omega)] at he
    exact he
  · rw [gap,twice_swap hb _ _ (by omega)]
    exact ha n (by omega)

end

end BMSZ.Counting.Symbols
