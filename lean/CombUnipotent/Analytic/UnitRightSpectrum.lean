import CombUnipotent.Analytic.UnitGeometry
import CombUnipotent.Analytic.RegularActions
import CombUnipotent.Analytic.UnitConjugation
import CombUnipotent.Analytic.UnitLines
import CombUnipotent.Analytic.UnitLocal

/-! # Right multiplication and singular parameters of a line -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem exp_rightOp_apply {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] (x v : R) :
    NormedSpace.exp (rightOp x) v = v * NormedSpace.exp x := by
  have hT := hasSum_apply (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (rightOp x)) v
  apply hT.unique
  change HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((rightOp x ^ n) v)) (v * NormedSpace.exp x)
  simpa only [rightOp_pow, mul_smul_comm] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x).mul_left v

end BMSZ.Counting.Analytic
