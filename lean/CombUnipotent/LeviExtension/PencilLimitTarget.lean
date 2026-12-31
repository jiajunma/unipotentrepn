import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # Three value_succ steps reduce the shifted value to Y.tail -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {Y F : SYD} {c : Signs}

/-- Three value_succ steps reduce the shifted value to Y.tail. -/
theorem pencil_limit_target (z : Change) (n : ℕ) :
    value (z.apply Y) (n + 1 + 2) = value Y (n + 1) := by
  unfold Change.apply
  simp only [value_succ, List.tail_cons]

end BMSZ.Theory.LeviExtension.Effective
