import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUTrace
import CombUnipotent.CountingProof.HOneUDelta
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- The right regular trace is the regular character. -/
theorem doubleAction_right_trace_eq [Fintype W] (g : W) : LinearMap.trace ℂ (W → ℂ) (doubleAction W (1, g)) = if g = 1 then (Nat.card W : ℂ) else 0 := by
  rw [doubleAction_right_trace (Pi.basisFun ℂ W) g]
  simp_rw [regularEntry_delta]
  by_cases h : g = 1
  · subst g
    simp [Nat.card_eq_fintype_card]
  · simp [h]

end BMSZ.Counting.Hecke
