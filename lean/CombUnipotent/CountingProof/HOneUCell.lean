import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUBoth
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- All nonzero diagonal entries belong to a single double cell. -/
theorem regularDiagonal_cell [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] (i j : W) (hi : regularDiagonal d X i ≠ 0) (hj : regularDiagonal d X j ≠ 0) : j ∈ regularCell d i := by
  exact ⟨regularDiagonal_both d X i j hi hj, regularDiagonal_both d X j i hj hi⟩

end BMSZ.Counting.Hecke
