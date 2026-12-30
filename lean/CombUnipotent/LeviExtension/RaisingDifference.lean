import CombUnipotent.LeviExtension.LineEvaluation
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Differences of operators raising degree -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns Module

/-- A difference of two operators raising degree also raises degree. -/
theorem raising_difference {Y : Type} [AddCommGroup Y] [Module ℂ Y] (F : ℕ → End ℂ Y)
    (A B : End ℂ Y) (ha : Raises F A) (hb : Raises F B) :
  Raises F (A - B : End ℂ Y) := by
  constructor
  · intro y
    simp only [LinearMap.sub_apply, map_sub, ha.1, hb.1, sub_zero]
  · intro n y
    simp only [LinearMap.sub_apply, map_sub, ha.2, hb.2]

end BMSZ.Theory.LeviExtension.CompactLift
