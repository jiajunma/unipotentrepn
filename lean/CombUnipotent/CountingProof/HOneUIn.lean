import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- A stable submodule containing the input contains its convolution. -/
theorem regularProjection_mem [Fintype W] [FiniteDimensional ℂ V] (X : Representation ℂ W V) (U : Submodule ℂ (W → ℂ)) (hU : BiStable U) (u : W → ℂ) (hu : u ∈ U) : regularProjection X u ∈ U := by
  rw [regularProjection]
  refine U.sum_mem ?_
  intro g hg
  exact U.smul_mem _ (hU (1, g) u hu)

end BMSZ.Counting.Hecke
