import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Augmenting twice-tail-typed data preserves typing -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Augmenting twice-tail-typed data preserves typing. -/
theorem pencil_induced_sign (κ : Kind) (F : SYD) {δ : Bool} (ht : Typed κ F) : Typed κ (augment (if δ = false then SYD.value F 0 else (0,0)) F.tail.tail) := by
  have htail : Typed κ F.tail.tail := by
    have h := ht.tail.tail
    rw [dual_dual κ] at h
    exact h
  have ha : RowOK κ (if δ = false then SYD.value F 0 else (0, 0)) := by
    by_cases hδ : δ = false
    · rw [if_pos hδ, value_zero F]
      exact ht.head
    · rw [if_neg hδ]
      exact ok_zero κ
  exact Typed.augment_ok htail ha

end BMSZ.Theory.LeviExtension.Effective
