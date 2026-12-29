import CombUnipotent.Theory.JAMSNeutralNorm
import CombUnipotent.Theory.JAMSPacket
import CombUnipotent.Theory.JAMSScalarKernel

/-! # The sharp type A bound for the squared half-neutral parameter -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Orbit

/-- Sorting does not affect the squared norm, with the indexing used
by the defining Verma relations. -/
theorem linear_values_square {n : ℕ} {xs : DualPart} (hs : xs.sum = n) :
    (∑ i : Fin n, ((linearValues xs).getD i.val 0) ^ 2) = NeutralSquare.norm xs := by
  rw [NeutralSquare.getD_squares (linearValues xs) ((SplitCenter.neutral_length xs).trans hs)]
  exact NeutralSquare.sorted_squares _

theorem neutral_square_bound {n : ℕ} {xs : DualPart} (hs : xs.sum = n) :
    (∑ i : Fin n, ((linearValues xs).getD i.val 0) ^ 2) ≤
      ∑ i : Fin n, Family.linear.twiceRho n i.val ^ 2 := by
  subst n
  rw [linear_values_square (xs := xs) rfl]
  exact NeutralSquare.norm_le xs

theorem neutral_square_lt {n : ℕ} {xs : DualPart} (hs : xs.sum = n)
    (hp : ∀ i ∈ xs, 0 < i) (hl : 2 ≤ xs.length) :
    (∑ i : Fin n, ((linearValues xs).getD i.val 0) ^ 2) <
      ∑ i : Fin n, Family.linear.twiceRho n i.val ^ 2 := by
  subst n
  rw [linear_values_square (xs := xs) rfl]
  exact NeutralSquare.norm_lt hp hl

theorem neutral_square_eq_iff {n : ℕ} {xs : DualPart} (hs : xs.sum = n)
    (hp : ∀ i ∈ xs, 0 < i) :
    (∑ i : Fin n, ((linearValues xs).getD i.val 0) ^ 2) =
      (∑ i : Fin n, Family.linear.twiceRho n i.val ^ 2) ↔ xs.length ≤ 1 := by
  constructor
  · intro he
    by_contra! h
    exact (neutral_square_lt hs hp h).ne he
  · subst n
    rw [linear_values_square (xs := xs) rfl]
    intro hl
    change NeutralSquare.norm xs = NeutralSquare.rhoNorm xs.sum
    match xs with
    | [] =>
      have hz := NeutralSquare.rho_cube 0
      norm_num at hz
      rw [NeutralSquare.norm_nil, List.sum_nil]
      omega
    | [a] => simp [NeutralSquare.norm_cons, NeutralSquare.norm_nil]
    | _ :: _ :: _ => simp at hl

end BMSZ.Theory.Paper.JAMS
