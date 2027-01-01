import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Evaluation of the translate needed in the Schur average. -/
theorem doubleAction_conjugate [Fintype W] (s a : W) (u : W → ℂ) (x : W) : doubleAction W (s⁻¹, s⁻¹ * a) u x = u (s * x * s⁻¹ * a) := by
  rw [doubleAction_apply, regularOperator_apply]
  simp only [inv_inv, mul_assoc]

end BMSZ.Counting.Hecke
