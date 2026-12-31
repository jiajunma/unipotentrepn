import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Componentwise inequality for Signs -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Componentwise inequality for Signs. -/
theorem pencil_induced_positive (b : Signs) : a ≤ b + a := by
  change a.1 ≤ b.1 + a.1 ∧ a.2 ≤ b.2 + a.2
  exact ⟨Nat.le_add_left a.1 b.1, Nat.le_add_left a.2 b.2⟩

end BMSZ.Theory.LeviExtension.Effective
