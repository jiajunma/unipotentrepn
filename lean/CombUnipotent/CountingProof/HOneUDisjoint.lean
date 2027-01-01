import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUEqual
import CombUnipotent.CountingProof.HOneUReflexive
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Two double cells are disjoint when one index is outside the other cell. -/
theorem regularCell_disjoint [Fintype W] (d : Basis W ℂ (W → ℂ)) {i j o : W} (ho : o ∉ regularCell d i) (hj : j ∈ regularCell d i) : j ∉ regularCell d o := by
  intro hjo
  apply ho
  have hOeq : regularCell d o = regularCell d i :=
    (regularCell_eq d hjo).symm.trans (regularCell_eq d hj)
  rw [← hOeq]
  exact regularCell_self d o

end BMSZ.Counting.Hecke
