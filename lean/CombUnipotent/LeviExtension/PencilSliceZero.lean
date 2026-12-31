import CombUnipotent.LeviExtension.PencilInducedZero
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Empty shape forces all value row sums to vanish -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}
    {xs : DualPart} {o : Bool}

/-- Empty shape forces all value row sums to vanish. -/
theorem pencil_slice_zero (h : HasShape W []) : point ([] : SYD) = point W := by
  apply pencil_induced_zero
  intro n
  rw [row_count W n]
  have h0 : (cols W).getD n 0 = 0 := by
    simpa using h n
  have h1 : (cols W).getD (n + 1) 0 = 0 := by
    simpa using h (n + 1)
  rw [h0, h1]

end BMSZ.Theory.LeviExtension.Effective
