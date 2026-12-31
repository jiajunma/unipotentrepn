import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # The weight formula forces oddFree when rows Y = k+1 -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {Y F : SYD} {c : Signs}

/-- The weight formula forces oddFree when rows Y = k+1. -/
theorem pencil_limit_grading (hy : Permitted κ k Y) (hu : rows Y = k+1) (h : orthogonal κ = true) : oddFree κ = true := by
  have hrows : ¬ rows Y ≤ k := by
    rw [hu]
    exact Nat.not_succ_le_self k
  have hw := hy.weight
  simp [SYD.multiplicity, hrows, h] at hw
  cases hodd : oddFree κ with
  | true => rfl
  | false => simp [hodd, hu] at hw

end BMSZ.Theory.LeviExtension.Effective
