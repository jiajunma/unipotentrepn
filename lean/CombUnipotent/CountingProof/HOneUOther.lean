import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUCell
import CombUnipotent.CountingProof.HOneUDisjoint
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Every other cell contributes zero. -/
theorem regularDiagonal_other [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] (i : W) (hi : regularDiagonal d X i ≠ 0) (o : W) (ho : o ∉ regularCell d i) (j : W) : (if j ∈ regularCell d o then regularDiagonal d X j else 0) = 0 := by
  by_cases hj : regularDiagonal d X j = 0
  · simp [hj]
  · have hji : j ∈ regularCell d i := regularDiagonal_cell d X i j hi hj
    have hjo : j ∉ regularCell d o := regularCell_disjoint d ho hji
    simp [hjo]

end BMSZ.Counting.Hecke
