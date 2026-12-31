import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Rewrite the correction and cancel its common summand -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Rewrite the correction and cancel its common summand. -/
theorem pencil_induced_identity (hy : Permitted κ k Y) (hc : c ∈ choices κ k Y) (hg : k < rows Y → orthogonal κ = true ∧ rows Y = k + 1) (hr : ∀ m : ℕ, SYD.value Y m = SYD.value F (m+2) + (if m = 0 ∧ (exceptional (orthogonal κ) k (cols Y)) = false then SYD.value F 0 else (0,0))) (h0 : SYD.value F 0 = SYD.value (term κ k Y c) 0) (n : ℕ) : SYD.value F (n+2) = SYD.value (term κ k Y c) (n+2) := by
  have hrn := hr n
  rw [h0] at hrn
  have hlim := pencil_limit_normalized hy hg hc n
  exact add_right_cancel (hrn.symm.trans hlim.symm)

end BMSZ.Theory.LeviExtension.Effective
