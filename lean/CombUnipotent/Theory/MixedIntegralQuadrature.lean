import CombUnipotent.Theory.MixedIntegralCompactHull
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Positive quadrature with the normalization of the given measure -/

noncomputable section
namespace BMSZ.Theory.MixedIntegral.Quadrature
open Set MeasureTheory
open scoped Classical

variable {K E : Type} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : K → E}
variable [MeasurableSpace K] [OpensMeasurableSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [NeZero μ]

theorem exact_sum (hf : Continuous f) :
    ∃ n : ℕ, n ≤ Module.finrank ℝ E + 1 ∧ ∃ (w : Fin n → ℝ) (p : Fin n → K),
      (∀ i, 0 < w i) ∧ ∑ i, w i = μ.real Set.univ ∧
      ∑ i, w i • f (p i) = ∫ k, f k ∂μ := by
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have h := (convex_convexHull ℝ (Set.range f)).average_mem
    (compact_hull hf).isClosed (Filter.Eventually.of_forall fun k ↦
      subset_convexHull ℝ _ (Set.mem_range_self k)) hi
  obtain ⟨n,hn,w,p,hw,hs,ha⟩ := finite_support h
  have hp : 0 < μ.real Set.univ := measureReal_univ_pos
  refine ⟨n,hn,fun i ↦ μ.real Set.univ * w i,p,fun i ↦ mul_pos hp (hw i),?_,?_⟩
  · rw [← Finset.mul_sum,hs,mul_one]
  · simp_rw [mul_smul,← Finset.smul_sum,ha,measure_smul_average]

variable {ι : Type} [Fintype ι]

theorem simultaneous (a : K → ι → ℂ) (ha : Continuous a) :
    ∃ n : ℕ, n ≤ Module.finrank ℝ (ι → ℂ) + 1 ∧ ∃ (w : Fin n → ℝ) (p : Fin n → K),
      (∀ i, 0 < w i) ∧ ∑ i, w i = μ.real Set.univ ∧
      ∀ j, ∑ i, w i • a (p i) j = ∫ k, a k j ∂μ := by
  obtain ⟨n,hn,w,p,hw,hs,h⟩ := exact_sum μ ha
  refine ⟨n,hn,w,p,hw,hs,fun j ↦ ?_⟩
  have hi := ha.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  let L : (ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
  have he := congrArg L h
  rw [map_sum,← L.integral_comp_comm hi] at he
  simp only [map_smul] at he
  exact he

end BMSZ.Theory.MixedIntegral.Quadrature
