import CombUnipotent.Cell.Board

/-! # Weights and primitive positions on the good strings -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

open DualPart Orbit
variable {xs : DualPart} {γ : RootType} {i : ℕ}

def fullGroup : RootType → Bool
  | .Bplus | .Bminus | .C => true
  | .D | .M => false

def goodBoard (xs : DualPart) (γ : RootType) : Board :=
  ⟨fullGroup γ,if oddRows γ then xs.length/2 else 0⟩

def halves (xs : DualPart) (i : ℕ) := xs.getD i 0 / 2

/-- Multiplicities of the nonzero absolute weights, taken in order of
increasing magnitude. Each such block gives a symmetric group. -/
def factors (xs : DualPart) (t : ℕ) := width xs (2*t+1)

theorem widths (h : xs.SortedGE) : Widths (factors xs) (halves xs) := by
  intro t i
  rw [factors,width_iff h,halves]
  omega

def pos (γ : RootType) (j : ℕ) := γ.pairStart j - 1

theorem pos_injective (γ : RootType) : Function.Injective (pos γ) := by
  intro i j h
  cases γ <;> simp only [pos,RootType.pairStart] at h <;> omega

theorem rows_at (h : OrbitInput xs γ) (j : ℕ) :
    row xs (γ.pairStart j) = xs.getD (pos γ j) 0 ∧
      row xs (γ.pairStart j+1) = xs.getD (pos γ j+1) 0 := by
  cases γ <;> simp [row,h.regular,pos,RootType.pairStart]

theorem row_data (h : OrbitInput xs γ) (i : ℕ) :
    (0 < xs.getD i 0 ↔ i < xs.length) ∧
    xs.getD i 0 = 2 * halves xs i +
      (if oddRows γ = true ∧ i < xs.length then 1 else 0) := by
  unfold halves
  by_cases hi : i < xs.length
  · have hm := List.getElem_mem hi
    have hp := h.positive _ hm
    have ht := h.row_mod _ hm
    simp only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some,hi,and_true]
    cases he : oddRows γ <;> simp [he] at ht ⊢ <;> omega
  · simp [List.getD,hi]

theorem primitive_iff (h : OrbitInput xs γ) (j : ℕ) :
    j ∈ primitivePairs xs γ ↔
    halves xs (pos γ j+1) < halves xs (pos γ j) ∧
      (oddRows γ = false ∨ pos γ j+1 < xs.length) := by
  rw [mem_primitivePairs_of_goodParity h.parity,(rows_at h j).1,(rows_at h j).2,
    (row_data h _).1]
  have hx := (row_data h (pos γ j)).2
  have hy := (row_data h (pos γ j+1)).2
  cases he : oddRows γ <;> simp [he] at hx hy ⊢
  · omega
  · intro hp
    split_ifs at * <;> omega

def CanSwap (b : Board) (d : ℕ → ℕ) (i : ℕ) :=
  b.entry i = b.entry (i+1) ∧ d (i+1) < d i

theorem stopped (h : OrbitInput xs γ) (hi : xs.length ≤ i) : halves xs i = 0 := by
  have := (row_data h i).1
  unfold halves
  omega

theorem at_pos (h : OrbitInput xs γ) (j : ℕ) :
    CanSwap (goodBoard xs γ) (halves xs) (pos γ j) ↔ j ∈ primitivePairs xs γ := by
  rw [CanSwap,primitive_iff h]
  have hc := h.length_C
  have hd := h.length_D
  cases γ <;> simp [pos,RootType.pairStart,goodBoard,fullGroup,oddRows,Board.tie_even,Board.tie_odd] at *
  all_goals omega

theorem active_pos (h : OrbitInput xs γ)
    (hi : CanSwap (goodBoard xs γ) (halves xs) i) : ∃ j, pos γ j = i := by
  obtain ⟨ha,hb⟩ := hi
  have ht := h.length_C
  have hd := h.length_D
  have hn : i < xs.length := lt_of_not_ge fun hw ↦ by
    rw [stopped h hw] at hb
    exact Nat.not_lt_zero _ hb
  refine ⟨i/2,?_⟩
  obtain ⟨j,rfl|rfl⟩ : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2,by omega⟩
  · rw [Board.tie_even] at ha
    cases γ <;> simp [pos,RootType.pairStart,goodBoard,fullGroup,oddRows] at ha hd ⊢; omega
  · rw [Board.tie_odd] at ha
    cases γ <;> simp [pos,RootType.pairStart,goodBoard,fullGroup,oddRows] at ha ht ⊢ <;> omega

theorem canSwap_iff (h : OrbitInput xs γ) (i : ℕ) :
    CanSwap (goodBoard xs γ) (halves xs) i ↔
      ∃ j ∈ primitivePairs xs γ, pos γ j = i := by
  constructor
  · intro hi
    obtain ⟨j,rfl⟩ := active_pos h hi
    exact ⟨j,(at_pos h _).mp hi,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact (at_pos h _).mpr hj

end BMSZ.Counting.Symbols
