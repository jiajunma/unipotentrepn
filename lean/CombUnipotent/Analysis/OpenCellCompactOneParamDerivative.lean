import CombUnipotent.Analysis.OpenCellCompactOneParamFrame

/-! # Automatic differentiation of continuous matrix directions -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace OneParam
open NormedSpace
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  (β : ℝ → R) (hc : Continuous β) (h₀ : β 0 = 1)
  (h : ∀ x y, β (x+y) = β x * β y)

include hc h₀ h in
theorem differentiable : Differentiable ℝ β := by
  let F := fun x ↦ ∫ t in (0:ℝ)..x, β t
  have hd (x) : HasDerivAt F (β x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  obtain ⟨r,hr⟩ : ∃ r, IsUnit (F r) := by
    have hs := (hd 0).tendsto_slope_zero
    rw [h₀] at hs
    obtain ⟨r,h₁,h₂⟩ := (Eventually.and
      (show ∀ᶠ r : ℝ in 𝓝[≠] 0, r ≠ 0 from self_mem_nhdsWithin)
      (hs.eventually (Units.isOpen.mem_nhds isUnit_one))).exists
    change IsUnit (r⁻¹ • (F (0+r) - F 0)) at h₂
    rw [show F 0 = 0 by simp [F],zero_add,sub_zero] at h₂
    have he := ((isUnit_iff_ne_zero.mpr h₁).map (algebraMap ℝ R)).mul h₂
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,smul_smul,mul_inv_cancel₀ h₁,
      one_smul] at he
    exact ⟨r,he⟩
  have he : β = fun x ↦ (F (x+r) - F x) * Ring.inverse (F r) := by
    funext x
    have he : β x * F r = F (x+r) - F x := by
      unfold F
      have hh := (ContinuousLinearMap.mul ℝ R (β x)).intervalIntegral_comp_comm
        (hc.intervalIntegrable (μ := volume) 0 r)
      change ∫ t in (0:ℝ)..r, β x * β t = β x * ∫ t in (0:ℝ)..r, β t at hh
      rw [← hh]
      simp_rw [← h]
      rw [intervalIntegral.integral_comp_add_left,add_zero,← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x (x+r)),add_sub_cancel_left]
    rw [← he,mul_assoc,Ring.mul_inverse_cancel _ hr,mul_one]
  rw [he]
  have hg : Differentiable ℝ F := fun x ↦ (hd x).differentiableAt
  exact ((hg.comp (differentiable_id.add_const _)).sub hg).mul (differentiable_const _)
end OneParam
end Compact
end BMSZ.Analysis.OpenCell
