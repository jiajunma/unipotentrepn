import CombUnipotent.Cell.GoodColumns

/-! # There is only one ordered path on the repeated bad strings -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

open DualPart Orbit
open Analysis (Kind)
open scoped Classical
noncomputable section

variable {xs : DualPart} {s : Kind}

def doubleRows (xs : DualPart) := glRaw [] xs

theorem copied (hs : xs.SortedGE) (i : ℕ) :
    (doubleRows xs).getD i 0 = xs.getD (i/2) 0 := by
  apply eq_of_forall_lt_iff
  intro t
  rw [doubleRows,← width_iff (glRaw_sorted _ _),glRaw_width,← width_iff hs]
  change i < 0 + 2 * width xs t ↔ _
  omega

theorem bad_factors (xs : DualPart) (t : ℕ) :
    factors (doubleRows xs) t = 2 * factors xs t := by
  rw [doubleRows,factors,glRaw_width]
  exact Nat.zero_add _

def badBoard (xs : DualPart) (s : Kind) : Board :=
  ⟨Bad.odd s,if Bad.odd s then xs.length else 0⟩

abbrev BadPath (xs : DualPart) (s : Kind) :=
  Path (badBoard xs s).entry (factors (doubleRows xs))

theorem bad_no_choice (hs : xs.SortedGE) (s : Kind) (i : ℕ) :
    ¬CanSwap (badBoard xs s) (halves (doubleRows xs)) i := by
  rintro ⟨ha,hd⟩
  rw [halves,halves,copied hs,copied hs] at hd
  obtain ⟨j,rfl|rfl⟩ : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2,by omega⟩
  · rw [show (2*j+1)/2=2*j/2 by omega] at hd
    exact (lt_irrefl _) hd
  · rw [Board.tie_odd] at ha
    have hn : xs.length ≤ j := by
      cases he : Bad.odd s <;> simp [badBoard,he] at ha; omega
    rw [show (2*j+1)/2=j by omega,List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD,List.getElem?_eq_none hn] at hd
    simp at hd

def onlyChoice (hs : xs.SortedGE) (s : Kind) :
    Unit ≃ Choices (badBoard xs s).entry (halves (doubleRows xs)) where
  toFun _ := ⟨fun _ ↦ False,fun _ he ↦ he.elim⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv c := by
    apply Subtype.ext
    funext i
    exact propext ⟨False.elim,fun hi ↦ bad_no_choice hs s i (c.prop i hi)⟩

def badPaths (hs : xs.SortedGE) (s : Kind) : Unit ≃ BadPath xs s :=
  (onlyChoice hs s).trans (choicesEquiv (badBoard xs s).twoRows (widths (glRaw_sorted _ _)))

theorem badPaths_final (hs : xs.SortedGE) (s : Kind) (x : BadPath xs s) :
    x.added (halves (doubleRows xs) 0) = halves (doubleRows xs) := by
  obtain ⟨u,rfl⟩ := (badPaths hs s).surjective x
  funext i
  change min (halves (doubleRows xs) 0)
    (halves (doubleRows xs) (swapAt (fun _ ↦ False) i)) = _
  have he : swapAt (fun _ ↦ False) i = i := by simp [swapAt]
  rw [he]
  exact min_eq_right ((widths (glRaw_sorted [] xs)).sorted (Nat.zero_le _))

theorem bad_read (hs : xs.SortedGE) (h : Bad.Valid xs s) :
    Reads (badBoard xs s) (halves (doubleRows xs)) (Bad.shapes (diagram xs hs)) := by
  constructor
  · funext j
    simp only [Board.L,Bad.shapes,Bad.left_col,column_diagram,halves,copied hs]
    have he : (badBoard xs s).left j / 2 = j := by
      unfold Board.left
      split <;> omega
    rw [he]
    by_cases hj : j < xs.length
    · have ho := h xs[j] (List.getElem_mem hj)
      cases hp : Bad.odd s <;>
        simp [Board.initial,badBoard,hp,hj] at ho ⊢ <;> omega
    · cases hp : Bad.odd s <;> simp [Board.initial,badBoard,hp,hj,List.getD]
  · funext j
    simp only [Board.R,Bad.shapes,Bad.right_col,column_diagram,halves,copied hs]
    have he : (badBoard xs s).right j / 2 = j := by
      unfold Board.right
      split <;> omega
    rw [he]

theorem bad_output (hs : xs.SortedGE) (h : Bad.Valid xs s) (x : BadPath xs s) :
    Reads (badBoard xs s) (x.added (halves (doubleRows xs) 0))
      (Bad.shapes (diagram xs hs)) := by
  rw [badPaths_final hs]
  exact bad_read hs h

end

end BMSZ.Counting.Symbols
