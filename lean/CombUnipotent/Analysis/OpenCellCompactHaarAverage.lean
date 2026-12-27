import CombUnipotent.Analysis.OpenCellCompactHaarChange

/-! # Local domination of chart integrals by Haar measure -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace MatrixBox
open ContinuousLinearMap
variable {K A E : Type*} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [NormedRing A] [NormedAlgebra ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : K →* A} {u : E → K} {v : A → E}
variable [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {s t D : Set E}
variable [T2Space K] [CompactSpace K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] (ν : Measure K)
  [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] [ν.IsMulRightInvariant]


theorem average (hu : Continuous u) (ht : IsCompact t)
    (hh : ∀ᶠ g in 𝓝 1, Shift u s t g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D ⊆ s, IsCompact D → ∀ f : C(K,ℝ), (∀ x, 0 ≤ f x) →
      (∫ x in D, f (u x) ∂μ) ≤ C * ∫ k, f k ∂ν := by
  obtain ⟨o,ho,hop,h₁⟩ := mem_nhds_iff.mp hh
  have hp : 0 < ν.real o :=
    ENNReal.toReal_pos (hop.measure_pos ν ⟨1,h₁⟩).ne' (measure_ne_top _ _)
  refine ⟨2 * μ.real t / ν.real o,by positivity,?_⟩
  intro D hDs hD f hf
  let F := fun (g : K) (y : E) ↦ f (g*u y)
  have hi : Integrable (Function.uncurry F) (ν.prod (μ.restrict t)) := by
    rw [← Measure.restrict_univ (μ := ν),Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (isCompact_univ.prod ht)
    exact (f.continuous.comp (continuous_fst.mul (hu.comp continuous_snd))).continuousOn
  have hle : (∫ _ in o, 1/2 * (∫ x in D, f (u x) ∂μ) ∂ν) ≤
      ∫ g, ∫ y in t, F g y ∂μ ∂ν := by
    refine le_trans ?_ (setIntegral_le_integral (s := o) hi.integral_prod_left
      (Eventually.of_forall fun g ↦ integral_nonneg (fun y ↦ hf _)))
    exact setIntegral_mono_on (integrable_const _) hi.integral_prod_left.integrableOn
      hop.measurableSet (fun g hg ↦ change μ g (ho hg) hu ht hD hDs f hf)
  rw [setIntegral_const,smul_eq_mul,integral_integral_swap hi] at hle
  simp_rw [F,integral_mul_right_eq_self] at hle
  rw [setIntegral_const,smul_eq_mul] at hle
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith

theorem domination (S : Extension.MatrixFrame T u) (hT : Continuous T) (hu : Continuous u)
    (hz : u 0 = 1) (hs : ContDiff ℝ ∞ (T ∘ u)) :
    ∃ s ∈ 𝓝 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ D ⊆ s, IsCompact D →
      ∀ f : C(K,ℝ), (∀ x, 0 ≤ f x) → (∫ x in D, f (u x) ∂μ) ≤ C * ∫ k, f k ∂ν := by
  obtain ⟨s,h,hh⟩ := uniform S hT hu hz hs
  exact ⟨s,h,average μ ν hu (isCompact_closedBall _ _) hh⟩

end MatrixBox

end Compact
end BMSZ.Analysis.OpenCell
