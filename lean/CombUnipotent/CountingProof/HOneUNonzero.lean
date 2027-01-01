import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- A nonzero diagonal entry detects a nonzero image vector. -/
theorem regularProjection_ne_zero [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) (i : W) (hi : regularDiagonal d X i ≠ 0) : regularProjection X (d i) ≠ 0 := by
  intro h
  apply hi
  simp only [regularDiagonal, h, map_zero, Finsupp.zero_apply]

end BMSZ.Counting.Hecke
