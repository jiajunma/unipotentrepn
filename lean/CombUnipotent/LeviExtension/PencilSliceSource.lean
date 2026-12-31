import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Extract the third column and first row difference from the shape hypothesis -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}
    {xs : DualPart} {o : Bool}

/-- Extract the third column and first row difference from the shape hypothesis. -/
theorem pencil_slice_source (hf : HasShape F (induce o k xs)) :
    rows F.tail.tail = (collapsed o k (first xs)).c ∧
      (value F 0).1 + (value F 0).2 =
        (collapsed o k (first xs)).a - (collapsed o k (first xs)).b := by
  have h0 : (induce o k xs).getD 0 0 = (collapsed o k (first xs)).a := by
    simp [induce, Triple.cols, List.getD]
  have h1 : (induce o k xs).getD 1 0 = (collapsed o k (first xs)).b := by
    simp [induce, Triple.cols, List.getD]
  have h2 : (induce o k xs).getD 2 0 = (collapsed o k (first xs)).c := by
    simp [induce, Triple.cols, List.getD]
  have hcol2 : rows F.tail.tail = (cols F).getD 2 0 := by
    calc
      rows F.tail.tail = first (cols F.tail.tail) :=
        (first_cols F.tail.tail).symm
      _ = first ((cols F).tail.tail) := by
        rw [← tail_cols F.tail, ← tail_cols F]
      _ = ((cols F).tail.tail).getD 0 0 := by
        simp [first]
      _ = ((cols F).tail).getD (0 + 1) 0 := by
        exact (SYD.get_tail ((cols F).tail) 0).symm
      _ = ((cols F).tail).getD 1 0 := by
        simp
      _ = (cols F).getD (1 + 1) 0 := by
        exact (SYD.get_tail (cols F) 1).symm
      _ = (cols F).getD 2 0 := by
        rfl
  constructor
  · exact (hcol2.trans (hf 2)).trans h2
  · calc
      (value F 0).1 + (value F 0).2 =
          (cols F).getD 0 0 - (cols F).getD 1 0 := by
        simpa using (row_count F 0)
      _ = (induce o k xs).getD 0 0 - (induce o k xs).getD 1 0 := by
        rw [hf 0, hf 1]
      _ = (collapsed o k (first xs)).a - (collapsed o k (first xs)).b := by
        rw [h0, h1]

end BMSZ.Theory.LeviExtension.Effective
