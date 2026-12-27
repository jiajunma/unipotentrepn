import CombUnipotent.MYD.Diagram
import CombUnipotent.MYD.MarkedCycle

/-!
# Nonzero marked rows for the primitive choices

A primitive pair starts at row i of the dual partition. The BV diagram has
at least one row of length i+1, including the case of a final even unpaired row.
-/

namespace DualPart
open BMSZ.Orbit

variable {dp : DualPart} {γ : RootType} {j : ℕ} {E : ILS}

/-- In a strict pair (x,y) the second BV column has height y+1,
strictly greater than any column coming from the remaining pairs. -/
private theorem bvPairs_pivot (h : OrbitInput dp γ)
    (hs : dp.getD (2*j+1) 0 < dp.getD (2*j) 0)
    (he : (dp.getD (2*j) 0 - dp.getD (2*j+1) 0) % 2 = 0) :
    (bvPairs dp).getD (2*j+2) 0 < (bvPairs dp).getD (2*j+1) 0 := by
  induction j generalizing dp γ with
  | zero =>
    match dp with
    | [] => simp at hs
    | [x] =>
      have hx : x % 2 = 0 := by simpa using he
      simp [bvPairs,hx]
    | x :: y :: xs =>
      have hxy : x ≠ y := (show y < x by simpa using hs).ne'
      have hb := h.tail.tail.pairs.bound y (List.pairwise_cons.mp h.tail.sorted.pairwise).1
      simp only [Nat.mul_zero,Nat.zero_add,bvPairs,ite_eq_right hxy,List.getD_cons_succ,
        List.getD_cons_zero]
      cases hv : bvPairs xs with
      | nil => simp
      | cons a as =>
        rw [hv] at hb
        exact Nat.lt_succ_of_le (hb a List.mem_cons_self)
  | succ j ih =>
    rw [Nat.mul_succ] at hs he ⊢
    match dp with
    | [] => simp at hs
    | [_] => simp at hs
    | _ :: _ :: xs =>
      have ht := ih h.tail.tail hs he
      rw [bvPairs]
      split <;> exact ht

/-- The column drop is at index pairStart j, with zero-based column indices. -/
theorem choice_pivot (h : OrbitInput dp γ) (hj : j ∈ primitivePairs dp γ) :
    (bvCols dp γ).getD (γ.pairStart j+1) 0 < (bvCols dp γ).getD (γ.pairStart j) 0 := by
  obtain ⟨hs,he⟩ := (mem_primitivePairs dp γ j).mp hj
  cases dp with
  | nil => simp [row,h.regular] at hs
  | cons x xs =>
    cases γ <;> simp only [row,h.regular,RootType.pairStart,Nat.add_sub_cancel] at hs he
    all_goals first | exact bvPairs_pivot (j := j) h hs he
                    | exact bvPairs_pivot (j := j) h.tail hs he

private theorem IsDiagram.nonzero_of_drop (hd : IsDiagram dp γ E) {i : ℕ}
    (hi : (bvCols dp γ).getD (i+1) 0 < (bvCols dp γ).getD i 0) :
    E.markedRows i ≠ (0,0) := by
  intro hz
  have hc := SYD.row_count E.unmark i
  rw [hd.shape i,hd.shape (i+1),← show E.signedRows i = SYD.value E.unmark i by rfl,
    ILS.signedRows_eq,hz] at hc
  exact (Nat.sub_pos_of_lt hi).ne' hc.symm

/-- Each primitive bit can be read at length pairStart j + 1. -/
theorem IsDiagram.choice_nonzero (hd : IsDiagram dp γ E) (h : OrbitInput dp γ)
    (hj : j ∈ primitivePairs dp γ) : E.markedRows (γ.pairStart j) ≠ (0,0) :=
  hd.nonzero_of_drop (choice_pivot h hj)

/-- The independent determinant bit has a nonzero row pair at length one. -/
theorem IsDiagram.det_nonzero (hd : IsDiagram dp γ E) (h : OrbitInput dp γ)
    (ho : PBP.IsB γ ∨ γ = .D ∧ dp ≠ []) : E.markedRows 0 ≠ (0,0) := by
  apply hd.nonzero_of_drop
  apply bv_first_gt_second h
  · rcases ho with (hb|hb)|⟨hd,_⟩ <;> simp [*]
  · rcases ho with (rfl|rfl)|⟨_,hn⟩ <;> simp [*]

end DualPart
