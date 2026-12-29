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

theorem singular_parameter_iff {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (x : R) {z : ℂ}
    (hz : z ≠ 0) :
    z ∈ singularParameters x ↔ z⁻¹ ∈ spectrum ℂ x := by
  have h := spectrum.smul_mem_smul_iff (a := x) (s := z⁻¹) (r := Units.mk0 z hz)
  change z * z⁻¹ ∈ spectrum ℂ (z • x) ↔ z⁻¹ ∈ spectrum ℂ x at h
  rw [mul_inv_cancel₀ hz, spectrum.mem_iff, map_one] at h
  exact h

end BMSZ.Counting.Analytic
