import CombUnipotent.Orbit.Rank

/-! # Column data for the power ranks of strings

The list xs gives row lengths in the paper. In the diagram convention
used for the signed coordinates the strings occupy columns, so the
column list for the rank filtration is taken after transposition.
The formulas tolerate trailing zero entries.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open LinearMap Module

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

open BMSZ.Orbit

variable {xs : DualPart}

theorem lengths_step (xs : DualPart) (r : ℕ) :
    (xs.map (· - r)).sum = width xs r + (xs.map (· - (r+1))).sum := by
  induction xs with
  | nil => simp [width]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, width_cons, ih]
    split <;> omega

theorem transpose_height (hs : xs.SortedGE) (r : ℕ) :
    (diagram xs hs).transpose.colLens.getD r 0 = width xs r := by
  rw [YoungDiagram.colLens_getD, YoungDiagram.colLen_transpose, row_diagram]

theorem transpose_tail (hs : xs.SortedGE) (r : ℕ) :
    ((diagram xs hs).transpose.colLens.drop r).sum = (xs.map (· - r)).sum := by
  induction r with
  | zero =>
    rw [List.drop_zero, YoungDiagram.sum_colLens_eq_card, YoungDiagram.card_transpose,
      card_diagram]
    simp
  | succ r ih =>
    rw [drop_step, transpose_height, lengths_step] at ih
    exact Nat.add_left_cancel ih

theorem ranks_of_rows [FiniteDimensional ℂ V] (hs : xs.SortedGE) (T : Module.End ℂ V) :
    HasColumns T (diagram xs hs).transpose.colLens ↔
      ∀ r : ℕ, powerRank T r = (xs.map (· - r)).sum := by
  simp only [HasColumns, transpose_tail hs]

theorem sum_over_rows (xs : DualPart) (r : ℕ) :
    (∑ j : Fin xs.length, (xs.get j - r)) = (xs.map (· - r)).sum := by
  have h := congrArg (List.map (· - r)) (List.ofFn_get xs)
  rw [List.map_ofFn] at h
  rw [← List.sum_ofFn]
  exact congrArg List.sum h
end BMSZ.Counting.Neutral
