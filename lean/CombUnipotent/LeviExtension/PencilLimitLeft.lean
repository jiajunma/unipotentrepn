import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # The first branch of exceptional is excluded and the second vanishes -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {Y F : SYD} {c : Signs}

/-- The first branch of exceptional is excluded and the second vanishes. -/
theorem pencil_limit_left (hu : rows Y = k + 1) (h : orthogonal κ = true) : exceptional (orthogonal κ) k (cols Y) = false := by
  have hle : ¬ k + 1 ≤ k := by
    intro hle
    exact Nat.not_le_of_lt (Nat.lt_succ_self k) hle
  simp [exceptional, first_cols, hu, h, hle]

end BMSZ.Theory.LeviExtension.Effective
