import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- A principal span contains its defining vector. -/
theorem principalSpan_self [Fintype W] (d : Basis W ℂ (W → ℂ)) (i : W) : d i ∈ principalSpan d i := by
  apply Wall.basic d
  exact Relation.ReflTransGen.refl

end BMSZ.Counting.Hecke
