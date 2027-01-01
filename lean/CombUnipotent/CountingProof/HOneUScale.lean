import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Cancellation of a nonzero scalar in submodule membership. -/
theorem regular_cancel_scalar [Fintype W] (U : Submodule ℂ (W → ℂ)) (c : ℂ) (hc : c ≠ 0) (u : W → ℂ) (h : c • u ∈ U) : u ∈ U := by
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using U.smul_mem c⁻¹ h

end BMSZ.Counting.Hecke
