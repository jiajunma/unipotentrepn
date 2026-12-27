import CombUnipotent.CountingProof.LegacyTwistC

/-! # Faithfulness of the finite pairs of column tuples used as dictionary keys -/

namespace BMSZ.Counting.LegacyTwist

open LegacyFill

/-- The finite sequence of nonempty words on one side of a painting. -/
def tuple (D : PaintedYoungDiagram) : List Word :=
  (List.range (D.shape.rowLen 0)).map (LegacyFill.column D)

/-- Missing words are read as empty, as in getz. -/
theorem tuple_column (D : PaintedYoungDiagram) (j : ℕ) :
    (tuple D).getD j [] = LegacyFill.column D j := by
  by_cases hj : j < D.shape.rowLen 0
  · have h : j < (tuple D).length := by simpa [tuple]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    simp [tuple]
  · have h : (tuple D).length ≤ j := by simpa [tuple] using Nat.le_of_not_lt hj
    have hz : D.shape.colLen j = 0 := Nat.eq_zero_of_not_pos (by
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
      exact hj)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
    simp [column,hz]

theorem tuple_height (D : PaintedYoungDiagram) (j : ℕ) :
    ((tuple D).getD j []).length = D.shape.colLen j := by
  rw [tuple_column, column_length]

theorem tuple_paint (D : PaintedYoungDiagram) (i j : ℕ) :
    ((tuple D).getD j []).getD i .dot = D.paint i j := by
  rw [tuple_column]
  by_cases hi : i < D.shape.colLen j
  · exact column_getD hi
  · have h : (column D j).length ≤ i := by simpa using Nat.le_of_not_lt hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, D.paint_outside i j
      (by rwa [YoungDiagram.mem_iff_lt_colLen])]
    rfl

theorem tuple_injective : Function.Injective tuple := by
  intro D E h
  apply PaintedYoungDiagram.ext'
  · ext ⟨i,j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen,
      ← tuple_height D, ← tuple_height E, h]
  · funext i j
    rw [← tuple_paint D, ← tuple_paint E, h]

theorem packed_tuple (t : PBP) : packed t = (tuple t.P, tuple t.Q) := rfl

/-- The columns used by the twist and by the recursive filler are
definitionally the same, even at an out-of-range index. -/
theorem packed_read (t : PBP) (j : ℕ) :
    ((packed t).1.getD j [], (packed t).2.getD j []) =
      ((read t).1 j, (read t).2 j) :=
  Prod.ext (tuple_column t.P j) (tuple_column t.Q j)

theorem packed_eq_iff {s t : PBP} :
    packed s = packed t ↔ s.P = t.P ∧ s.Q = t.Q := by
  rw [packed_tuple, packed_tuple, Prod.mk.injEq, tuple_injective.eq_iff,
    tuple_injective.eq_iff]

theorem packed_eq_iff_of_label {s t : PBP} (h : s.γ = t.γ) :
    packed s = packed t ↔ s = t := by
  constructor
  · intro he
    exact PBP.ext'' h (packed_eq_iff.mp he).1 (packed_eq_iff.mp he).2
  · exact congrArg packed

theorem labelled_injective : Function.Injective (fun t : PBP ↦ (t.γ, packed t)) := by
  intro s t h
  exact (packed_eq_iff_of_label (Prod.mk.inj h).1).mp (Prod.mk.inj h).2

variable {γ : RootType} {P Q : YoungDiagram}

theorem packed_injective (γ : RootType) (P Q : YoungDiagram) :
    Function.Injective (fun t : PBPSet γ P Q ↦ packed t.val) := by
  intro s t h
  exact Subtype.ext ((packed_eq_iff_of_label (s.property.1.trans t.property.1.symm)).mp h)

/-- The two finite tuples can also be read directly from the four
strip choices, by the word formulas of LegacyFill. -/
theorem packed_paintings (a : Run γ P Q) :
    packed (paintings γ P Q a).val =
      ((List.range (P.rowLen 0)).map (fun j ↦ word (pathsOf a).left.read (P.colLen j) j),
       (List.range (Q.rowLen 0)).map (fun j ↦ word (pathsOf a).right.read (Q.colLen j) j)) := by
  unfold packed
  rw [(paintings γ P Q a).property.2.1, (paintings γ P Q a).property.2.2,
    funext (left_word a), funext (right_word a)]

theorem packed_run_injective (γ : RootType) (P Q : YoungDiagram) :
    Function.Injective (fun a : Run γ P Q ↦ packed (paintings γ P Q a).val) :=
  (packed_injective γ P Q).comp (paintings γ P Q).injective

end BMSZ.Counting.LegacyTwist
