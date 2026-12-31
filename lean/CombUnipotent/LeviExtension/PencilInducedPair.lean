import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # The value sums agree at every index -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- The value sums agree at every index. -/
theorem pencil_induced_pair {xs : DualPart} (h : HasShape F xs) (ha : cols A = xs) (n : ℕ) : (SYD.value F n).1 + (SYD.value F n).2 = (SYD.value A n).1 + (SYD.value A n).2 := by
  rw [row_count F n, row_count A n]
  rw [h n, h (n + 1), ha]

end BMSZ.Theory.LeviExtension.Effective
