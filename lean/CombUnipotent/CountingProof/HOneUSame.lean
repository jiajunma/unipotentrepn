import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUCell
import CombUnipotent.CountingProof.HOneUEqual
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- The cell containing one nonzero entry retains the full diagonal. -/
theorem regularDiagonal_same [Fintype W] [FiniteDimensional ℂ V]
    (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible]
    (i : W) (hi : regularDiagonal d X i ≠ 0) (o : W)
    (ho : o ∈ regularCell d i) (j : W) :
    (if j ∈ regularCell d o then regularDiagonal d X j else 0) =
      regularDiagonal d X j := by
  by_cases hj : regularDiagonal d X j = 0
  · simp [hj]
  · have hji : j ∈ regularCell d i := regularDiagonal_cell d X i j hi hj
    have hcell : regularCell d o = regularCell d i := regularCell_eq d ho
    have hjo : j ∈ regularCell d o := by
      rw [hcell]
      exact hji
    rw [if_pos hjo]

end BMSZ.Counting.Hecke
