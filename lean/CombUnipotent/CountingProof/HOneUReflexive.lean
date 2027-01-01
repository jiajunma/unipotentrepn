import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- A double cell contains its defining index. -/
theorem regularCell_self [Fintype W] (d : Basis W ℂ (W → ℂ)) (i : W) : i ∈ regularCell d i := by
  refine ⟨?_, ?_⟩ <;> exact Relation.ReflTransGen.refl

end BMSZ.Counting.Hecke
