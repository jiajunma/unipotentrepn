import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Evaluation of the right translation. -/
theorem doubleAction_right_apply [Fintype W] (g : W) (u : W → ℂ) (x : W) :
    doubleAction W (1, g) u x = u (x * g) := by
  rw [doubleAction_apply, regularOperator_apply]
  simp

end BMSZ.Counting.Hecke
