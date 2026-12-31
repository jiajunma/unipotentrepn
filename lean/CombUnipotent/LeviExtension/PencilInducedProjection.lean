import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Column equality gives the row and exceptional equalities -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Column equality gives the row and exceptional equalities. -/
theorem pencil_induced_projection {κ : Kind} {k : ℕ} {U Y : SYD} (he : cols Y = cols U) :
    rows Y = rows U ∧ exceptional (orthogonal κ) k (cols Y) = exceptional (orthogonal κ) k (cols U) := by
  exact ⟨(first_cols Y).symm.trans ((congrArg first he).trans (first_cols U)), congrArg (exceptional (orthogonal κ) k) he⟩

end BMSZ.Theory.LeviExtension.Effective
