import CombUnipotent.LeviExtension.LineEvaluation
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # The bottom pieces of the double derivative -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns Module

/-- The double shift has neither constant nor linear term. -/
theorem raising_first_two {Y : Type} [AddCommGroup Y] [Module ℂ Y] (F : ℕ → End ℂ Y)
    (A B : End ℂ Y) (ha : Raises F A) (hb : Raises F B) (x : Y) :
  F 0 (A (B x)) = 0 ∧ F 1 (A (B x)) = 0 := by
  refine ⟨ha.1 _, ?_⟩
  have h : F 1 (A (B x)) = A (F 0 (B x)) := ha.2 0 (B x)
  rw [h, hb.1, map_zero]

end BMSZ.Theory.LeviExtension.CompactLift
