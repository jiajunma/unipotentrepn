import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Construct Permitted Y from its type and the U bounds -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Construct Permitted Y from its type and the U bounds. -/
theorem pencil_induced_model (hU : Permitted κ k U) (he : cols Y = cols U) (ht : Typed κ Y) : Permitted κ k Y := by
  refine { typed := ht, positive := hU.positive, range := ?_, even := hU.even }
  rw [← second_cols Y, he, second_cols U]
  exact hU.range

end BMSZ.Theory.LeviExtension.Effective
