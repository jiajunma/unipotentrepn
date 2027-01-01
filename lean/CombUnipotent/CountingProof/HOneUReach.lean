import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUDetect
import CombUnipotent.CountingProof.HOneUIdeal
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Nonzero diagonal entries determine a path of the product action. -/
theorem regularDiagonal_reach [Fintype W] [FiniteDimensional ℂ V]
    (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible]
    (i j : W) (hi : regularDiagonal d X i ≠ 0) (hj : regularDiagonal d X j ≠ 0) :
    Wall.reach (doubleAction W) d i j := by
  refine principalSpan_detect d i j (regularProjection X (d j))
    (principalSpan_contains d X i hi (d j)) ?_
  simpa only [regularDiagonal] using hj

end BMSZ.Counting.Hecke
