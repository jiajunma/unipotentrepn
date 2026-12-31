import CombUnipotent.LeviExtension.PencilLimitZero
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # The permitted weight forces the row difference to be even -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {Y F : SYD} {c : Signs}

/-- The permitted weight forces the row difference to be even. -/
theorem pencil_limit_identity (hy : Permitted κ k Y) (h : rows Y ≤ k)
    (ho : exceptional (orthogonal κ) k (cols Y) = false) (hf : oddFree κ = true) :
    (k - rows Y) % 2 = 0 := by
  have hmult : multiplicity κ k (rows Y) = 1 := pencil_limit_zero hy h ho
  have hw := hy.weight
  rw [hmult, if_pos h, if_pos hf] at hw
  omega

end BMSZ.Theory.LeviExtension.Effective
