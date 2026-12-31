import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # The dual RowOK condition forces equal components -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- The dual RowOK condition forces equal components. -/
theorem pencil_induced_diagonal (h : oddFree κ = true) (hb : RowOK κ.dual b) : b.1 = b.2 := by
  simp only [RowOK, oddFree_dual, h, Bool.not_true, Bool.false_eq_true, if_false] at hb
  exact hb

end BMSZ.Theory.LeviExtension.Effective
