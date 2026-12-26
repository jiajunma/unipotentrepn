import CombUnipotent.Cell.Windows

/-! # The rows of the two special labels in Counting (8.6)–(8.9) -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

open DualPart Orbit

variable {xs : DualPart} {γ : RootType}

theorem read_empty (h : OrbitInput xs γ) :
    Reads (goodBoard xs γ) (halves xs) (shapes xs γ ∅) := by
  have he : out xs γ ∅ = halves xs := by
    funext i
    simp [out,moved,swapAt,placement]
  rw [← he]
  exact good_read h (mem_powerset.mpr (empty_subset _))

theorem initial_left (h : OrbitInput xs γ) (t : ℕ) :
    (goodBoard xs γ).initial t =
      if oddRows γ = true ∧ (goodBoard xs γ).left t < xs.length then 1 else 0 := by
  have hc := h.length_C
  have hd := h.length_D
  cases γ <;> simp [goodBoard,Board.initial,Board.left,oddRows,fullGroup] at *
  all_goals split_ifs <;> omega

theorem first_shape (h : OrbitInput xs γ) (j : ℕ) :
    (shapes xs γ ∅).1.rowLen j =
      (width xs (2*j) + (if fullGroup γ then 0 else 1))/2 := by
  apply eq_of_forall_lt_iff
  intro t
  rw [← YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_colLen,← (read_empty h).1,
    Board.L,initial_left h]
  have ht := (row_data h ((goodBoard xs γ).left t)).2
  have hw := width_iff h.sorted (2*j) ((goodBoard xs γ).left t)
  have hv : (goodBoard xs γ).left t = if fullGroup γ then 2*t+1 else 2*t := rfl
  rw [hv] at ht hw ⊢
  cases hf : fullGroup γ <;> simp only [hf,Bool.false_eq_true,ite_false,ite_true] at ht hw ⊢
  all_goals split_ifs at * <;> omega

theorem second_shape (h : OrbitInput xs γ) (j : ℕ) :
    (shapes xs γ ∅).2.rowLen j =
      (width xs (2*j+1) + (if fullGroup γ then 1 else 0))/2 := by
  apply eq_of_forall_lt_iff
  intro t
  rw [← YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_colLen,← (read_empty h).2,
    Board.R,halves]
  have hw := width_iff h.sorted (2*j+1) ((goodBoard xs γ).right t)
  have hv : (goodBoard xs γ).right t = if fullGroup γ then 2*t else 2*t+1 := rfl
  rw [hv] at hw ⊢
  cases hf : fullGroup γ <;> simp [hf] at hw ⊢ <;> omega

theorem bad_shape (μ : YoungDiagram) (j : ℕ) :
    (Bad.shapes μ).1.rowLen j = μ.rowLen (2*j) ∧
    (Bad.shapes μ).2.rowLen j = μ.rowLen (2*j+1) := by
  constructor <;> apply eq_of_forall_lt_iff <;> intro t <;>
    simp only [← YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_colLen,
      Bad.shapes,Bad.left_col,Bad.right_col] <;> omega


def addRows (μ ν : YoungDiagram) : YoungDiagram :=
  diagram ((μ.colLens ++ ν.colLens).mergeSort (· ≥ ·)) List.sortedGE_mergeSort

theorem width_columns (μ : YoungDiagram) (j : ℕ) :
    width μ.colLens j = μ.rowLen j := by
  rw [← row_diagram μ.colLens_sorted]
  unfold diagram
  rw [YoungDiagram.ofColLens_colLens]

theorem addRows_row (μ ν : YoungDiagram) (j : ℕ) :
    (addRows μ ν).rowLen j = μ.rowLen j + ν.rowLen j := by
  rw [addRows,row_diagram,← width_columns μ,← width_columns ν]
  unfold width
  rw [(List.mergeSort_perm _ _).countP_eq,List.countP_append]

theorem addRows_card (μ ν : YoungDiagram) :
    (addRows μ ν).card = μ.card + ν.card := by
  rw [addRows,card_diagram,(List.mergeSort_perm _ _).sum_eq,List.sum_append,
    YoungDiagram.sum_colLens_eq_card,YoungDiagram.sum_colLens_eq_card]

def joinRows (P Q : Weyl.Pair) : Weyl.Pair := (addRows P.1 Q.1,addRows P.2 Q.2)

def skip (γ : RootType) : ℕ := (!oddRows γ).toNat

theorem skip_le (γ : RootType) : skip γ ≤ 1 := by cases γ <;> decide

theorem row_shift (xs : DualPart) (γ : RootType) (j : ℕ) :
    let l := width xs (2*j+skip γ)
    let r := width xs (2*j+skip γ+1)
    width xs (2*(j+skip γ)) = (if oddRows γ then l else r) ∧
    width xs (2*j+1) = (if oddRows γ then r else l) := by
  dsimp only
  cases hp : oddRows γ <;> simp [skip,hp]
  rw [show 2*(j+1) = 2*j+1+1 by omega]

end BMSZ.Counting.Symbols
