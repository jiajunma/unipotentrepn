import CombUnipotent.LeviExtension.PencilSliceRight
import CombUnipotent.LeviExtension.PencilSliceZero
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Construct the required typed witness by induction on the shape list -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}
    {xs : DualPart} {o : Bool}

/-- Construct the required typed witness by induction on the shape list. -/
theorem pencil_slice_left (ht : Typed κ W) (h : HasShape W xs) : ∃ Y : SYD, cols Y = xs ∧ point Y = point W ∧ Typed κ Y := by
  revert ht h
  induction xs generalizing κ W with
  | nil =>
      intro ht h
      have hz : ∀ n, (SYD.value W n).1 + (SYD.value W n).2 = 0 := by
        intro n
        have h0 : (cols W).getD n 0 = 0 := by
          simpa using h n
        have h1 : (cols W).getD (n + 1) 0 = 0 := by
          simpa using h (n + 1)
        calc
          (SYD.value W n).1 + (SYD.value W n).2 =
              (cols W).getD n 0 - (cols W).getD (n + 1) 0 := row_count W n
          _ = 0 := by
            rw [h0, h1]
      have hp : point ([] : SYD) = point W := pencil_induced_zero hz
      refine ⟨[], rfl, hp, ?_⟩
      change True
      trivial
  | cons t ts ih =>
      intro ht h
      have htail : HasShape W.tail ts := by
        intro i
        calc
          (cols W.tail).getD i 0 = ((cols W).tail).getD i 0 := by
            rw [tail_cols W]
          _ = (cols W).getD (i + 1) 0 := (SYD.get_tail (cols W) i).symm
          _ = (t :: ts).getD (i + 1) 0 := h (i + 1)
          _ = ts.getD i 0 := by rfl
      obtain ⟨Y₀, he, hp, hy⟩ :=
        ih (κ := κ.dual) (W := W.tail) ht.tail htail
      have hrows (S : SYD) : rows S = (cols S).getD 0 0 := by
        have hfirst (L : List ℕ) : first L = L.getD 0 0 := by
          cases L with
          | nil => rfl
          | cons a l => rfl
        exact (first_cols S).symm.trans (hfirst (cols S))
      have hrowW : rows W = t := by
        calc
          rows W = (cols W).getD 0 0 := hrows W
          _ = (t :: ts).getD 0 0 := h 0
          _ = t := by rfl
      have hrowY : rows Y₀ = ts.getD 0 0 := by
        calc
          rows Y₀ = (cols Y₀).getD 0 0 := hrows Y₀
          _ = ts.getD 0 0 := by rw [he]
      have hrowT : rows W.tail = ts.getD 0 0 := (hrows W.tail).trans (htail 0)
      have hrowYtail : rows Y₀ = rows W.tail := hrowY.trans hrowT.symm
      have hrow : rows (hd W :: Y₀) = rows W := by
        calc
          rows (hd W :: Y₀) = (hd W).1 + (hd W).2 + rows Y₀ := by
            simpa using rows_split (hd W :: Y₀)
          _ = (hd W).1 + (hd W).2 + rows W.tail := by rw [hrowYtail]
          _ = rows W := (rows_split W).symm
      have hrowt : rows (hd W :: Y₀) = t := hrow.trans hrowW
      have hcol : cols (hd W :: Y₀) = t :: ts := by
        calc
          cols (hd W :: Y₀) = rows (hd W :: Y₀) :: cols Y₀ := by rfl
          _ = t :: ts := by rw [hrowt, he]
      have hpoint : point (hd W :: Y₀) = point W := by
        apply point_eq.mpr
        intro i
        cases i with
        | zero =>
            simp only [value_zero, hd_cons]
        | succ i =>
            simpa only [value_succ, List.tail_cons] using (point_eq.mp hp) i
      refine ⟨hd W :: Y₀, hcol, hpoint, ?_⟩
      change RowOK κ (hd W) ∧ Typed κ.dual Y₀
      exact ⟨ht.head, hy⟩

end BMSZ.Theory.LeviExtension.Effective
