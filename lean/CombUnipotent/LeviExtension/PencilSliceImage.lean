import CombUnipotent.LeviExtension.PencilSliceEntry
import CombUnipotent.LeviExtension.PencilSliceTarget
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Prove the shape by separating the zero and positive column indices -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}
    {xs : DualPart} {o : Bool}

/-- Prove the shape by separating the zero and positive column indices. -/
theorem pencil_slice_image (hg : k < first xs → o = true ∧ first xs = k + 1) (hf : HasShape F (induce o k xs)) : HasShape (augment (if (exceptional o k xs) = false then value F 0 else (0, 0)) F.tail.tail) xs := by
  intro n
  cases n with
  | zero =>
      change first (cols _) = first xs
      rw [first_cols]
      exact pencil_slice_entry hg hf
  | succ n =>
      exact pencil_slice_target (δ := exceptional o k xs) hf n

end BMSZ.Theory.LeviExtension.Effective
