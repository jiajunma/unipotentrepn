import CombUnipotent.LeviExtension.PencilLimitProjection
import CombUnipotent.LeviExtension.PencilLimitTarget
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # The normalized pencil limit follows by separating the n=0 boundary from successor indices -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {Y F : SYD} {c : Signs}

/-- The normalized pencil limit follows by separating the n=0 boundary from successor indices. -/
theorem pencil_limit_normalized (hy : Permitted κ k Y) (hg : k < rows Y → orthogonal κ = true ∧ rows Y = k+1) (ha : c ∈ choices κ k Y) (n : ℕ) : value (term κ k Y c) (n+2) + (if n = 0 ∧ exceptional (orthogonal κ) k (cols Y) = false then value (term κ k Y c) 0 else (0,0)) = value Y n := by
  cases n with
  | zero =>
      simpa using
        (pencil_limit_projection (κ := κ) (k := k) (Y := Y) (c := c) hy hg ha)
  | succ m =>
      have hnot : ¬ (m + 1 = 0 ∧ exceptional (orthogonal κ) k (cols Y) = false) := by
        intro h
        exact Nat.succ_ne_zero m h.1
      rw [if_neg hnot]
      have hzero : ((0, 0) : Signs) = (0 : Signs) := rfl
      rw [hzero, add_zero]
      exact pencil_limit_target (Y := Y) (changeRows κ k (rows Y) c) m

end BMSZ.Theory.LeviExtension.Effective
