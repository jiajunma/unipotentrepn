import CombUnipotent.LeviExtension.PencilSliceLeft
import CombUnipotent.LeviExtension.PencilInducedSign
import CombUnipotent.LeviExtension.PencilSliceImage
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Apply the pencil-slice witness lemma to the typed augmented slice -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}
    {xs : DualPart} {o : Bool}

/-- Apply the pencil-slice witness lemma to the typed augmented slice. -/
theorem pencil_slice_witness (hg : k < first xs → o = true ∧ first xs = k + 1)
    (hf : HasShape F (induce o k xs)) (ht : Typed κ F) :
    ∃ Y : SYD, cols Y = xs ∧ Typed κ Y := by
  have htype := pencil_induced_sign κ F (δ := exceptional o k xs) ht
  have hshape := pencil_slice_image hg hf
  obtain ⟨Y', hcols, -, htyped⟩ := pencil_slice_left htype hshape
  exact ⟨Y', hcols, htyped⟩

end BMSZ.Theory.LeviExtension.Effective
