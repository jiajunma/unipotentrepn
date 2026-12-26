import CombUnipotent.Cell.Special
import CombUnipotent.CountingProof.Pieri

/-! # Columns, symbol entries and the rank of a bipartition -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

open DualPart.Weyl LayerCuts

variable {b : Board} {P Q : Pair} {n : ℕ} {u : ℕ → ℕ}

namespace Board

variable (b : Board)

def flat (P : Pair) (i : ℕ) : ℕ :=
  if i%2 = b.full.toNat then P.1.colLen (i/2) else P.2.colLen (i/2)

@[simp] theorem flat_left (P : Pair) (j : ℕ) : b.flat P (b.left j) = P.1.colLen j := by
  cases hb : b.full <;> simp [flat,left,hb,Nat.add_mod,show (2*j+1)/2=j by omega]

@[simp] theorem flat_right (P : Pair) (j : ℕ) : b.flat P (b.right j) = P.2.colLen j := by
  cases hb : b.full <;> simp [flat,right,hb,Nat.add_mod,show (2*j+1)/2=j by omega]

theorem flat_sum (P : Pair) (j : ℕ) :
    b.flat P (2*j) + b.flat P (2*j+1) = P.1.colLen j + P.2.colLen j := by
  cases hb : b.full <;> simp [flat,hb,Nat.add_mod,show (2*j+1)/2=j by omega]; omega

theorem flat_range (P : Pair) (n : ℕ) :
    ∑ i ∈ range (2*n), b.flat P i = ∑ j ∈ range n, (P.1.colLen j + P.2.colLen j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,
      ih,sum_range_succ,add_assoc,flat_sum]

theorem flat_injective : Function.Injective b.flat := by
  intro P Q he
  apply Prod.ext
  · ext ⟨i,j⟩
    rw [YoungDiagram.mem_cells,YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_colLen,← b.flat_left P,← b.flat_left Q,he]
  · ext ⟨i,j⟩
    rw [YoungDiagram.mem_cells,YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_colLen,← b.flat_right P,← b.flat_right Q,he]

def baseline (i : ℕ) := if i % 2 = b.full.toNat then b.initial (i/2) else 0

@[simp] theorem baseline_left (j : ℕ) : b.baseline (b.left j) = b.initial j := by
  cases hb : b.full <;> simp [baseline,left,hb,Nat.add_mod,show (2*j+1)/2=j by omega]

@[simp] theorem baseline_right (j : ℕ) : b.baseline (b.right j) = 0 := by
  cases hb : b.full <;> simp [baseline,right,hb,Nat.add_mod]

/-- Formula for the two symbol rows, after subtracting their common shift. -/
def score (P : Pair) (i : ℕ) : ℤ :=
  (b.flat P i : ℤ) - (i/2 : ℕ) - (if i % 2 = b.full.toNat then (b.full.toNat : ℤ) else 0)

theorem score_left (P : Pair) (j : ℕ) :
    b.score P (b.left j) = (P.1.colLen j : ℤ) - j - b.full.toNat := by
  rw [score,flat_left]
  cases hb : b.full <;> simp [left,hb,Nat.add_mod,show (2*j+1)/2=j by omega]

theorem score_right (P : Pair) (j : ℕ) :
    b.score P (b.right j) = (P.2.colLen j : ℤ) - j := by
  rw [score,flat_right]
  cases hb : b.full <;> simp [right,hb,Nat.add_mod,show (2*j+1)/2=j by omega]

end Board

def FitsIn (P : Pair) (n : ℕ) := P.1.rowLen 0 ≤ n ∧ P.2.rowLen 0 ≤ n

theorem flat_area (b : Board) (hp : FitsIn P n) :
    ∑ i ∈ range (2*n), b.flat P i = Bad.rank P := by
  rw [Board.flat_range,sum_add_distrib,← card_cols P.1 hp.1,← card_cols P.2 hp.2]
  rfl

theorem flat_padded (b : Board) (hp : FitsIn P n) {i : ℕ} (hi : 2*n ≤ i) :
    b.flat P i = 0 := by
  unfold Board.flat
  split
  · exact zero_col (hp.1.trans (by omega))
  · exact zero_col (hp.2.trans (by omega))

theorem reads_iff : Reads b u P ↔ ∀ i, b.flat P i = b.baseline i + u i := by
  constructor
  · intro h i
    obtain ⟨j,rfl|rfl⟩ := b.covers i
    · simpa [Board.L] using (congrFun h.1 j).symm
    · simpa [Board.R] using (congrFun h.2 j).symm
  · intro h
    exact ⟨funext fun j ↦ by simpa [Board.L] using (h (b.left j)).symm,
      funext fun j ↦ by simpa [Board.R] using (h (b.right j)).symm⟩

theorem Reads.score (h : Reads b u P) :
    b.score P = fun i ↦ b.entry i + (u i : ℤ) := by
  funext i
  obtain ⟨j,rfl|rfl⟩ := b.covers i
  · rw [Board.score_left,← h.1,Board.L,Board.left_entry]
    omega
  · rw [Board.score_right,← h.2,Board.R,Board.right_entry]
    omega

end BMSZ.Counting.Symbols
