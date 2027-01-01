import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- A nonzero coordinate in the principal span yields a path. -/
theorem principalSpan_detect [Fintype W] (d : Basis W ℂ (W → ℂ)) (i j : W) (u : W → ℂ) (hu : u ∈ principalSpan d i) (h : d.repr u j ≠ 0) : Wall.reach (doubleAction W) d i j := by
  have hu' := (Wall.in_basal d {k | Wall.reach (doubleAction W) d i k} u).mp hu
  exact hu' j h

end BMSZ.Counting.Hecke
