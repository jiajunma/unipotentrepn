import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- The right trace is the sum of diagonal entries in any basis. -/
theorem doubleAction_right_trace [Fintype W] (d : Basis W ℂ (W → ℂ)) (g : W) : LinearMap.trace ℂ (W → ℂ) (doubleAction W (1, g)) = ∑ i : W, regularEntry d (1, g) i i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ d]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, regularEntry]

end BMSZ.Counting.Hecke
