import CombUnipotent.Analysis.OpenCellCompactScaleRatio

/-! # A compact coordinate neighbourhood suffices to compare the multipliers -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
open scoped Pointwise
namespace ParabolicScale
open MeasureTheory.Measure
variable {P X : Type*} [Group P] [MeasurableSpace P] [MeasurableSpace X]
  {μ : Measure X} {c : P →* ℝ≥0} {d : P → ℝ≥0∞}
variable [TopologicalSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P]
  [BorelSpace P] [SecondCountableTopology P] [T2Space P]
  (dp : Measure P) [dp.IsHaarMeasure]

variable [TopologicalSpace X] [BorelSpace X] [T2Space X]
  [SFinite μ] [IsFiniteMeasureOnCompacts μ]

include dp in
theorem Chart.ratio_local (A : Chart μ c d) (hq : Continuous A.q)
    {U : Set X} (hu : IsCompact U) (hn : U ∈ 𝓝 (A.q 1)) (hs : IsCompact (A.q ⁻¹' U))
    (hp : 0 < μ U) (p : P) : d p = (c p : ℝ≥0∞) * (modularCharacter p : ℝ≥0∞) := by
  let f := U.indicator (1 : X → ℝ≥0∞)
  have hf : Measurable f := measurable_one.indicator hu.measurableSet
  have ht : A.total dp f = dp (A.q ⁻¹' U)⁻¹ := by
    have he : (fun p ↦ f (A.q p⁻¹)) = ((A.q ⁻¹' U)⁻¹).indicator (1 : P → ℝ≥0∞) := by
      funext p
      by_cases h : A.q p⁻¹ ∈ U
      · exact (Set.indicator_of_mem h _).trans
          (Set.indicator_of_mem (show p ∈ (A.q ⁻¹' U)⁻¹ from h) (1 : P → ℝ≥0∞)).symm
      · exact (Set.indicator_of_notMem h _).trans
          (Set.indicator_of_notMem (show p ∉ (A.q ⁻¹' U)⁻¹ from h) _).symm
    rw [Chart.total,he,lintegral_indicator_one hs.inv.measurableSet]
  have hpos : 0 < A.total dp f := by
    rw [ht]
    apply dp.measure_pos_of_mem_nhds (x := 1)
    exact ((hq.comp continuous_inv).continuousAt (x := 1)).preimage_mem_nhds (t := U)
      (by simpa only [Function.comp_apply,inv_one] using hn)
  have hfin : A.total dp f < ⊤ := by rw [ht]; exact hs.inv.measure_lt_top
  have hg : (∫⁻ x, f x ∂μ) = μ U := lintegral_indicator_one hu.measurableSet
  exact A.ratio dp hf hf hpos.ne' hfin.ne (by rw [hg]; exact hp.ne')
    (by rw [hg]; exact hu.measure_lt_top.ne) p

end ParabolicScale
end Compact
end BMSZ.Analysis.OpenCell
