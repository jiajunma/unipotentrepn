import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.Specht.StripAverage
import CombUnipotent.JInduction.Central
import CombUnipotent.CountingProof.HOneUScale
import CombUnipotent.CountingProof.HOneUTimes
import CombUnipotent.CountingProof.HOneUTranslated
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- A nonzero convolution in a stable subspace recovers the character. -/
theorem regularProjection_character_mem [Fintype W] [FiniteDimensional ℂ V] (X : Representation ℂ W V) [X.IsIrreducible] (U : Submodule ℂ (W → ℂ)) (hU : BiStable U) (u : W → ℂ) (hu : regularProjection X u ∈ U) (a : W) (ha : regularProjection X u a ≠ 0) : X.character ∈ U := by
  refine regular_cancel_scalar U (regularProjection X u a) ha X.character ?_
  rw [regularProjection_scaled X u a]
  exact U.smul_mem _ (regular_conjugates_mem U hU _ hu a)

end BMSZ.Counting.Hecke
