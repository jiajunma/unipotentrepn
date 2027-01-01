import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUSum
import CombUnipotent.CountingProof.HOneURight
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- The image is a sum of right translates of the character. -/
theorem regularProjection_combination [Fintype W] [FiniteDimensional ℂ V] (X : Representation ℂ W V) (u : W → ℂ) :
    regularProjection X u = ∑ t : W, u t • doubleAction W (1, t⁻¹) X.character := by
  funext x
  rw [regularProjection_sum X u x]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, doubleAction_right_apply]
  apply Finset.sum_congr rfl
  intro t ht
  exact mul_comm _ _

end BMSZ.Counting.Hecke
