import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- An index of the double cell names that same double cell. -/
theorem regularCell_eq [Fintype W] (d : Basis W ℂ (W → ℂ)) {i j : W} (h : j ∈ regularCell d i) : regularCell d j = regularCell d i := by
  unfold regularCell at h ⊢
  exact Wall.double_eq h

end BMSZ.Counting.Hecke
