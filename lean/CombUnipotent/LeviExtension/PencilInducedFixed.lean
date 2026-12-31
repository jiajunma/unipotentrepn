import CombUnipotent.LeviExtension.PencilInducedDiagonal
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Membership in choices makes c diagonal, and the sum equality then forces b = c -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Membership in choices makes c diagonal, and the sum equality then forces b = c. -/
theorem pencil_induced_fixed (hu : rows Y ≤ k) (ho : oddFree κ = true) (hc : c ∈ choices κ k Y) (hb : RowOK κ.dual b) (hs : b.1 + b.2 = c.1 + c.2) : b = c := by
  simp only [choices] at hc
  rw [if_pos hu] at hc
  rw [if_pos ho] at hc
  rw [Finset.mem_singleton] at hc
  have hc_diag : c.1 = c.2 := by
    rw [hc]
    rfl
  have hb_diag : b.1 = b.2 := pencil_induced_diagonal ho hb
  have h1 : b.1 = c.1 := by omega
  have h2 : b.2 = c.2 := by omega
  exact Prod.ext h1 h2

end BMSZ.Theory.LeviExtension.Effective
