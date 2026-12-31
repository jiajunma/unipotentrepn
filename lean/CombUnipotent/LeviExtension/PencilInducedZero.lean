import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Vanishing row sums imply equality with the empty point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Vanishing row sums imply equality with the empty point. -/
theorem pencil_induced_zero (h : ∀ n : ℕ, (SYD.value W n).1 + (SYD.value W n).2 = 0) : point ([] : SYD) = point W := by
  have hnil : ∀ m : ℕ, SYD.value ([] : SYD) m = (0, 0) := by
    intro m
    induction m with
    | zero =>
        exact value_zero ([] : SYD)
    | succ m ih =>
        exact (value_succ ([] : SYD) m).trans ih
  apply point_eq.mpr
  intro n
  have hn := h n
  rw [hnil n]
  apply Prod.ext
  · change (0 : ℕ) = (SYD.value W n).1
    omega
  · change (0 : ℕ) = (SYD.value W n).2
    omega

end BMSZ.Theory.LeviExtension.Effective
