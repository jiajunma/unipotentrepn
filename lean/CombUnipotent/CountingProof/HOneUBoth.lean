import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUReach
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- The paths can be taken in the left and right generators. -/
theorem regularDiagonal_both [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] (i j : W) (hi : regularDiagonal d X i ≠ 0) (hj : regularDiagonal d X j ≠ 0) : Wall.both (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) d i j := by
  exact (Wall.mixed (c := d) (doubleAction W) i j).mpr
    (regularDiagonal_reach d X i j hi hj)

end BMSZ.Counting.Hecke
