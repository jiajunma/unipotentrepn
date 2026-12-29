import CombUnipotent.CountingProof.StringOperators
import CombUnipotent.Specht.DoubleStrings

/-! # Reindexing the strings by the cells of the diagram

The position along the string is the first coordinate of the cell.
Its second coordinate selects the row of the original partition.
The resulting linear isomorphism diagonalizes the neutral operator.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open LinearMap Module

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

open BMSZ.Orbit Diagonal

variable {xs : DualPart} (hs : xs.SortedGE)

theorem cell_length (j : Fin xs.length) : (diagram xs hs).colLen j.val = xs.get j := by
  rw [column_diagram, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt]
  rfl

def cell (j : Fin xs.length) (i : Fin (xs.get j)) : ↥(diagram xs hs).cells :=
  ⟨(i.val, j.val), YoungDiagram.mem_iff_lt_colLen.mpr (by rw [cell_length]; exact i.isLt)⟩

theorem cell_repr (c : ↥(diagram xs hs).cells) :
    ∃ j : Fin xs.length, ∃ i : Fin (xs.get j), cell hs j i = c := by
  have h : c.val.1 < (diagram xs hs).colLen c.val.2 := YoungDiagram.mem_iff_lt_colLen.mp c.prop
  have hj : c.val.2 < xs.length := by
    by_contra! hn
    rw [column_diagram, List.getD_eq_getElem?_getD, List.getElem?_eq_none hn] at h
    exact Nat.not_lt_zero _ h
  let j : Fin xs.length := ⟨c.val.2, hj⟩
  have hi : c.val.1 < xs.get j := by rw [← cell_length hs j]; exact h
  exact ⟨j, ⟨c.val.1, hi⟩, Subtype.ext rfl⟩

theorem cell_weight (j : Fin xs.length) (i : Fin (xs.get j)) :
    stringWeight (cell hs j i) = (xs.get j : ℤ) - 1 - 2 * i.val := by
  simp only [stringWeight, cell, cell_length]

def toStrings : (↥(diagram xs hs).cells → ℂ) →ₗ[ℂ] Strings xs where
  toFun f j i := f (cell hs j i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toStrings_injective : Function.Injective (toStrings hs) := by
  intro u v h
  funext c
  obtain ⟨j, i, rfl⟩ := cell_repr hs c
  exact congrFun (congrFun h j) i

include hs in
theorem strings_dimension : finrank ℂ (Strings xs) = xs.sum := by
  have h := (string_columns xs hs).size
  rw [YoungDiagram.sum_colLens_eq_card, YoungDiagram.card_transpose, card_diagram] at h
  exact h.symm

def cellEquiv : (↥(diagram xs hs).cells → ℂ) ≃ₗ[ℂ] Strings xs := by
  have h : finrank ℂ (↥(diagram xs hs).cells → ℂ) = finrank ℂ (Strings xs) := by
    rw [Module.finrank_pi, Fintype.card_coe, strings_dimension hs, ← card_diagram hs]
  exact LinearEquiv.ofBijective (toStrings hs) ⟨toStrings_injective hs,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp (toStrings_injective hs)⟩

theorem cell_diagonal (x : Strings xs) (c : ↥(diagram xs hs).cells) :
    (cellEquiv hs).symm ((strings xs).H x) c =
      (stringWeight c : ℂ) • (cellEquiv hs).symm x c := by
  have coord (y : Strings xs) (j : Fin xs.length) (i : Fin (xs.get j)) :
      (cellEquiv hs).symm y (cell hs j i) = y j i :=
    congrFun (congrFun ((cellEquiv hs).apply_symm_apply y) j) i
  obtain ⟨j, i, rfl⟩ := cell_repr hs c
  rw [coord, coord, cell_weight]
  exact row_weight _ (x j) i
end BMSZ.Counting.Neutral
