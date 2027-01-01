import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- The principal span is stable under the product. -/
theorem principalSpan_stable [Fintype W] (d : Basis W ℂ (W → ℂ)) (i : W) :
    BiStable (principalSpan d i) := by
  intro p u hu
  exact Wall.generated (ρ := doubleAction W) (b := d) i p u hu

end BMSZ.Counting.Hecke
