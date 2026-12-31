import CombUnipotent.LeviExtension.PencilInducedPositive
import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # The zero-index equation gives the desired inequality -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- The zero-index equation gives the desired inequality. -/
theorem pencil_induced_nonzero (hx : exceptional (orthogonal κ) k (cols Y) = false) (hr : ∀ n : ℕ, SYD.value Y n = SYD.value F (n + 2) + (if n = 0 ∧ (exceptional (orthogonal κ) k (cols Y)) = false then SYD.value F 0 else (0, 0))) : SYD.value F 0 ≤ hd Y := by
  have h0 := hr 0
  rw [if_pos ⟨rfl, hx⟩] at h0
  change SYD.value Y 0 = SYD.value F 2 + SYD.value F 0 at h0
  rw [value_zero Y] at h0
  rw [h0]
  exact pencil_induced_positive (a := SYD.value F 0) (SYD.value F 2)

end BMSZ.Theory.LeviExtension.Effective
