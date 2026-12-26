import CombUnipotent.Specht.DegreeBounds

/-! # Pieri's formula for arbitrary horizontal strips -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

/-- First force equality for all single deletions at a new level. -/
theorem degree_step (h : BranchingThrough degree n) (hr : R.card = n+1) :
    degree R = ∑ Q ∈ previous R, degree Q := by
  obtain ⟨P,hp⟩ := previous_nonempty (by omega : 0 < R.card)
  obtain ⟨he,hp⟩ := mem_previous.mp hp
  have hn : P.card = n := by omega
  have hu : (∑ Q ∈ up P (n+1), degree Q) ≤
      ∑ Q ∈ up P (n+1), ∑ S ∈ previous Q, degree S := by
    rw [one_box_sum h hn]
    refine (up_degree_le (by omega : P.card ≤ n+1)).trans_eq ?_
    rw [hn,Nat.choose_succ_self_right]
  have hl (Q) (hq : Q ∈ up P (n+1)) := previous_degree_le (mem_up.mp hq).1
  exact ((sum_eq_sum_iff_of_le hl).mp
    (le_antisymm (sum_le_sum hl) hu) R (mem_up.mpr ⟨hr,hp⟩)).symm

theorem degree_branching (n : ℕ) : BranchingThrough degree n := by
  induction n with
  | zero => intro P hp hle; omega
  | succ n ih =>
    intro P hp hle
    rcases hle.eq_or_lt with h|h
    · exact degree_step ih h
    · exact ih P hp (by omega)

theorem up_degree (hp : P.card ≤ n) :
    (∑ Q ∈ up P n, degree Q) = n.choose P.card * degree P :=
  weighted_pieri (degree_branching n) hp

/-- The row factor acts trivially on the letters outside im(i). -/
theorem row_pieri (i : Fin a ↪ Fin n) (s : Tableau a P) (t : Tableau n Q) :
    Module.finrank ℂ (rowSpace i (spechtRep s) (spechtRep t)) =
      if Horizontal P Q then 1 else 0 := by
  have hp : P.card = a := by simpa using Fintype.card_congr s.symm
  have hq : Q.card = n := by simpa using Fintype.card_congr t.symm
  have ha : a ≤ n := by simpa using Fintype.card_le_of_embedding i
  rw [← rowMult_eq i _ t]
  refine rowSharp i _ (row_pos i s) ?_ hq
  rw [up_degree (hp.trans_le ha),hp,degree_eq s]

end BMSZ.Counting.Pieri
