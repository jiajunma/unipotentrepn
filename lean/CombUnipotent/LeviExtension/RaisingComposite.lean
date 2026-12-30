import CombUnipotent.LeviExtension.LineEvaluation
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Homogeneous components of a double derivative -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns Module

/-- Two applications of degree-one operators shift the degree by two. -/
theorem raising_composite {Y : Type} [AddCommGroup Y] [Module ℂ Y] (F : ℕ → End ℂ Y)
    (A B : End ℂ Y) (ha : Raises F A) (hb : Raises F B)
    (n : ℕ) (x : Y) :
  F (n + 2) (A (B x)) = A (B (F n x)) := by
  rw [ha.2 (n + 1), hb.2]

end BMSZ.Theory.LeviExtension.CompactLift
