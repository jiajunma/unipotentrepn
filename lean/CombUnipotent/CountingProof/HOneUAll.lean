import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUCombination
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Containing the character implies containing the entire image. -/
theorem regularProjection_of_character [Fintype W] [FiniteDimensional ℂ V] (X : Representation ℂ W V) (U : Submodule ℂ (W → ℂ)) (hU : BiStable U) (hc : X.character ∈ U) (u : W → ℂ) : regularProjection X u ∈ U := by
  rw [regularProjection_combination]
  apply U.sum_mem
  intro t _
  exact U.smul_mem (u t) (hU (1, t⁻¹) X.character hc)

end BMSZ.Counting.Hecke
