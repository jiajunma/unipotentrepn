import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # Compute the two requested list entries directly -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {Y F : SYD} {c : Signs}

/-- Compute the two requested list entries directly. -/
theorem pencil_limit_source (z : Change) :
    value (z.apply Y) 0 = z.a ∧ value (z.apply Y) 2 = hd Y - z.r := by simp [Change.apply, value]

end BMSZ.Theory.LeviExtension.Effective
