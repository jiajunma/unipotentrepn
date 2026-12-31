import CombUnipotent.LeviExtension.PencilSliceSum
import CombUnipotent.LeviExtension.PencilSliceSource
import CombUnipotent.LeviExtension.PencilSliceDimension
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # The augmented second tail has the required row count -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}
    {xs : DualPart} {o : Bool}

/-- The augmented second tail has the required row count. -/
theorem pencil_slice_entry
    (hg : k < first xs → o = true ∧ first xs = k + 1)
    (hf : HasShape F (induce o k xs)) :
    rows (augment (if (exceptional o k xs) = false then SYD.value F 0 else (0, 0)) F.tail.tail) = first xs := by
  have S := pencil_slice_sum (F := F) (δ := exceptional o k xs)
  obtain ⟨h₃, h₀⟩ := pencil_slice_source hf
  rw [h₃, h₀] at S
  exact S.trans (pencil_slice_dimension hg)

end BMSZ.Theory.LeviExtension.Effective
