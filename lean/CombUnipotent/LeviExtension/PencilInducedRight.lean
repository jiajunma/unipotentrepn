import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # The row-sum equality passes to tails by shifting indices -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- The row-sum equality passes to tails by shifting indices. -/
theorem pencil_induced_right (h : ∀ n : ℕ, (SYD.value W n).1 + (SYD.value W n).2 = (SYD.value U n).1 + (SYD.value U n).2) : ∀ n : ℕ, (SYD.value W.tail n).1 + (SYD.value W.tail n).2 = (SYD.value U.tail n).1 + (SYD.value U.tail n).2 := by
  intro n
  simpa only [SYD.value_succ] using h (n + 1)

end BMSZ.Theory.LeviExtension.Effective
