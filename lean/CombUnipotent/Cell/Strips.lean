import CombUnipotent.Cell.Entries

/-! # Equivalence with ordinary Pieri steps followed by truncation -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

open DualPart.Weyl

variable {b : Board} {P Q : Pair} {r : ℕ} {s t : Finset ℕ}

/-- An untruncated step after twisting by sign. -/
structure Strips (r : ℕ) (P Q : Pair) : Prop where
  left : Pieri.Horizontal P.1 Q.1
  right : Pieri.Horizontal P.2 Q.2
  size : Bad.rank Q = Bad.rank P + r

def Raises (b : Board) (P Q : Pair) (s : Finset ℕ) :=
  ∀ i, b.flat Q i = b.flat P i + addAt s i

theorem Raises.score (h : Raises b P Q s) :
    b.score Q = raised (b.score P) s := by
  funext i
  simp only [Board.score,raised,h i]
  omega

theorem Raises.unique (h : Raises b P Q s) (g : Raises b P Q t) : s = t := by
  ext i
  have := Nat.add_left_cancel ((h i).symm.trans (g i))
  unfold addAt at this
  split_ifs at this <;> simp_all

theorem Raises.rank (h : Raises b P Q s) :
    Bad.rank Q = Bad.rank P + s.card := by
  let n := P.1.rowLen 0 + P.2.rowLen 0 + Q.1.rowLen 0 + Q.2.rowLen 0 + s.sup id + 1
  have hp : FitsIn P n := by unfold FitsIn n; omega
  have hq : FitsIn Q n := by unfold FitsIn n; omega
  have hs : s ⊆ range (2*n) := by
    intro i hi
    have : i ≤ s.sup id := le_sup (f := id) hi
    exact mem_range.mpr (by unfold n; omega)
  rw [← flat_area b hq,← flat_area b hp]
  unfold Raises at h
  simp only [h,sum_add_distrib]
  congr 1
  have he := sum_added hs
  exact_mod_cast he

theorem Raises.strips (h : Raises b P Q s) : Strips s.card P Q := by
  refine ⟨fun j ↦ ?_,fun j ↦ ?_,h.rank⟩
  · have he := h (b.left j)
    simp only [Board.flat_left,addAt] at he
    split at he <;> omega
  · have he := h (b.right j)
    simp only [Board.flat_right,addAt] at he
    split at he <;> omega

def changed (b : Board) (P Q : Pair) :=
  (range (2*(Q.1.rowLen 0 + Q.2.rowLen 0))).filter fun i ↦ b.flat P i < b.flat Q i

theorem mem_changed (b : Board) (P Q : Pair) (i : ℕ) :
    i ∈ changed b P Q ↔ b.flat P i < b.flat Q i := by
  rw [changed,mem_filter,mem_range]
  refine and_iff_right_of_imp fun hi ↦ lt_of_not_ge fun hn ↦ ?_
  rw [flat_padded b (show FitsIn Q (Q.1.rowLen 0 + Q.2.rowLen 0) by unfold FitsIn; omega) hn] at hi
  exact Nat.not_lt_zero _ hi

theorem Strips.raises (h : Strips r P Q) (b : Board) : Raises b P Q (changed b P Q) := by
  intro i
  simp only [addAt,mem_changed]
  have he : b.flat P i ≤ b.flat Q i ∧ b.flat Q i ≤ b.flat P i + 1 := by
    unfold Board.flat
    split
    · exact h.left _
    · exact h.right _
  split <;> omega

theorem Strips.card (h : Strips r P Q) (b : Board) : (changed b P Q).card = r :=
  Nat.add_left_cancel ((h.raises b).rank.symm.trans h.size)

/-- Twice the difference of the two a-values, in all sufficiently large
symbols. The right side is twice the a-value of the sign of S_r. -/
def MinDegree (b : Board) (r : ℕ) (P Q : Pair) :=
  ∃ n₀, ∀ n ≥ n₀, twice (range n) (b.score Q) - twice (range n) (b.score P) =
    (r : ℤ) * (r - 1 : ℤ)

theorem Raises.minimal (h : Raises b P Q s) :
    MinDegree b s.card P Q ↔ Largest (b.score P) s := by
  rw [← truncated_iff,MinDegree,h.score,Truncated]
  constructor
  · rintro ⟨n₀,h₀⟩
    refine ⟨n₀ + s.sup id + 1,fun n hn ↦ ⟨?_,(h₀ n (by omega)).symm⟩⟩
    intro i hi
    have : i ≤ s.sup id := le_sup (f := id) hi
    exact mem_range.mpr (by omega)
  · rintro ⟨n₀,h₀⟩
    exact ⟨n₀,fun n hn ↦ (h₀ n hn).2.symm⟩

theorem step_iff (b : Board) (P Q : Pair) (r : ℕ) :
    Strips r P Q ∧ MinDegree b r P Q ↔
    ∃ s, s.card = r ∧ Raises b P Q s ∧ Largest (b.score P) s := by
  constructor
  · rintro ⟨h,he⟩
    exact ⟨_,h.card b,h.raises b,(h.raises b).minimal.mp (by rwa [h.card b])⟩
  · rintro ⟨s,rfl,h,he⟩
    exact ⟨h.strips,h.minimal.mpr he⟩

end BMSZ.Counting.Symbols
