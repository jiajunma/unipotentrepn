import CombUnipotent.Theory.JAMSLowerTrace

/-! # Weights read from the defining matrix entries -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open Module

/-- The difference of the two actual diagonal entries in the chosen flag. -/
def entryWeight (f : Family) {n : ℕ} (i j : Fin n) : Module.Dual ℂ (matrixDiagonal f n) where
  toFun H := H.val.val i i - H.val.val j j
  map_add' := by
    intro H K
    change H.val.val i i + K.val.val i i - (H.val.val j j + K.val.val j j) = _
    exact add_sub_add_comm _ _ _ _
  map_smul' := by
    intro c H
    change c * H.val.val i i - c * H.val.val j j = c * (H.val.val i i - H.val.val j j)
    exact (mul_sub _ _ _).symm

end BMSZ.Theory.Paper.JAMS.Family
