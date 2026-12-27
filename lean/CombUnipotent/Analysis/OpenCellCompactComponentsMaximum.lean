import CombUnipotent.Analysis.OpenCellCompactComponentsTrace

/-! # A maximum on the identity component of a compact matrix cover -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
namespace Component
open ContinuousLinearMap
open NormedSpace
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  (T : K →* ((W) →L[ℝ] (W))) (hT : Continuous T) (score : (W →L[ℝ] W) →L[ℝ] ℝ)

include hT in
theorem maximum (k : K) :
    ∃ t ∈ connectedComponent (1:K), ∀ X : W →L[ℝ] W,
      (∃ d : ℝ → K, Direction d ∧ ∀ r : ℝ, T (d r) = exp (r • X)) →
      score (T (k⁻¹*t) * X) = 0 := by
  let f := fun t ↦ score (T (k⁻¹*t))
  have hf : Continuous f := score.continuous.comp (hT.comp (continuous_const.mul continuous_id))
  obtain ⟨t,ht,hm⟩ := isClosed_connectedComponent.isCompact.exists_isMaxOn
    ⟨(1:K),mem_connectedComponent⟩ hf.continuousOn
  refine ⟨t,ht,?_⟩
  rintro X ⟨d,hd,he⟩
  have hu (r) : t*d r ∈ connectedComponent (1:K) := by
    rw [connectedComponent_eq ht]
    exact (isPreconnected_range (continuous_const.mul hd.cont :
      Continuous fun s ↦ t*d s)).subset_connectedComponent
        ⟨0,by change t*d 0 = t; rw [hd.zero,mul_one]⟩ (Set.mem_range_self r)
  have h₀ : IsLocalMax (fun r : ℝ ↦ score (T (k⁻¹*t) * exp (r • X))) 0 := by
    refine Eventually.of_forall fun r ↦ ?_
    have h : f (t*d r) ≤ f t := hm (hu r)
    unfold f at h
    rw [← mul_assoc,map_mul,he] at h
    simpa only [zero_smul,exp_zero,mul_one] using h
  have := FiniteDimensional.completeSpace ℝ W
  have hy := (hasDerivAt_exp_smul_const X (0:ℝ)).const_mul (T (k⁻¹*t))
  rw [zero_smul,exp_zero,one_mul] at hy
  exact h₀.hasDerivAt_eq_zero (score.hasFDerivAt.comp_hasDerivAt 0 hy)

end Component
end Compact
end BMSZ.Analysis.OpenCell
