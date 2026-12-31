import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Membership in the diagonal split from dual RowOK -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Membership in the diagonal split from dual RowOK -/
theorem pencil_induced_split (h : oddFree κ = false) (hb : RowOK κ.dual b) {d : ℕ} (hsize : b.1 + b.2 = d) : b ∈ splits κ d (eqPair d) := by
  rw [RowOK, oddFree_dual, h, quaternionic_dual] at hb
  apply mem_splits.mpr
  refine ⟨hsize, ?_, hb⟩
  change b.1 ≤ d ∧ b.2 ≤ d
  constructor <;> omega

end BMSZ.Theory.LeviExtension.Effective
