import CombUnipotent.Analysis.OpenCellCompactIwasawaIntegral

/-! # Right invariance of the product integral -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {J K Ω : Type*} [Group J] [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω] [MeasurableSpace K]
  {P : Subgroup J} {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0} {dk : Measure K}
namespace Iwasawa
variable [IsTopologicalGroup J] [MeasurableSpace J] [BorelSpace J] [SecondCountableTopology J]
  [IsTopologicalGroup K] [BorelSpace K] [SecondCountableTopology K]
  (R : Flag P p i δ) {dp : Measure P}
  [dp.IsMulLeftInvariant] [SFinite dp] (hm : Modulus δ dp)
  (dk : Measure K) [dk.IsMulLeftInvariant] [dk.IsMulRightInvariant] [SFinite dk]
  (dj : Measure J) [dj.IsMulLeftInvariant] [dj.IsMulRightInvariant] [SFinite dj]
include R
variable [T2Space J] [WeaklyLocallyCompactSpace J] [IsFiniteMeasureOnCompacts dj] [dj.IsOpenPosMeasure]

include hm dj in
theorem right (g : J) {F : J → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ k, ∫⁻ t : P, F (t * i k * g) ∂dp ∂dk) =
      ∫⁻ k, ∫⁻ t : P, F (t * i k) ∂dp ∂dk := by
  obtain ⟨D,hD,h1⟩ := exists_compact_mem_nhds (1 : J)
  have hn := ((isOpen_interior.measure_pos dj
    ⟨1,mem_interior_iff_mem_nhds.mpr h1⟩).trans_le (measure_mono interior_subset)).ne'
  let C := D.indicator fun x ↦ (δ x : ℝ≥0∞)⁻¹
  have hc : Measurable C := by
    apply Measurable.indicator _ hD.measurableSet
    simp only [ENNReal.coe_nnreal_eq]
    exact R.multiplier.measurable.coe_nnreal_real.ennreal_ofReal.inv
  have he : (∫⁻ x, C x * (δ x : ℝ≥0∞) ∂dj) = dj D := by
    rw [← lintegral_indicator_one hD.measurableSet]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ D
    · have h : (δ x : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (R.positive _).ne'
      simp [C,hx,ENNReal.inv_mul_cancel h ENNReal.coe_ne_top]
    · simp [C,hx]
  have hc' : Measurable (fun x ↦ F (x*g)) := hf.comp (continuous_id.mul continuous_const).measurable
  have h := comparison R hm dk dj hc hc'
  rw [(measurePreserving_mul_right dj g).lintegral_comp hf,← comparison R hm dk dj hc hf,he] at h
  have hu : Measurable (fun z : P × K ↦ act i z 1) :=
    (act_meas R).comp (measurable_id.prodMk measurable_const)
  replace h := (ENNReal.mul_right_inj hn hD.measure_lt_top.ne).mp h
  rw [lintegral_prod_symm (fun z ↦ F (act i z 1 * g)) (hc'.comp hu).aemeasurable,
    lintegral_prod_symm (fun z ↦ F (act i z 1)) (hf.comp hu).aemeasurable] at h
  simpa only [act,mul_one] using h

open scoped Pointwise
omit [IsTopologicalGroup K] [SecondCountableTopology J] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] [BorelSpace J] [T2Space J] in
theorem patch [CompactSpace K] [T2Space Ω]
    (dp : Measure P) [IsFiniteMeasureOnCompacts dp] [dp.IsOpenPosMeasure] :
    ∃ D : Set J, IsCompact D ∧
      (∀ x k, x * i k ∈ D ↔ x ∈ D) ∧
      dp ((↑) ⁻¹' D) ≠ 0 ∧ dp ((↑) ⁻¹' D) ≠ ⊤ := by
  obtain ⟨C,hC,h1⟩ := exists_compact_mem_nhds (1 : J)
  let D := C * Set.range i
  have hd : IsCompact D := hC.mul (isCompact_range R.compact)
  have ht (x) (hx : x ∈ D) (k) : x * i k ∈ D := by
    obtain ⟨y,hy,_,⟨l,rfl⟩,rfl⟩ := hx
    exact ⟨y,hy,_,Set.mem_range_self (l*k),by rw [map_mul,mul_assoc]⟩
  refine ⟨D,hd,fun x k ↦ ⟨fun hx ↦ ?_,fun h ↦ ht _ h _⟩,?_,
    (R.closed.isClosedEmbedding_subtypeVal.isCompact_preimage hd).measure_lt_top.ne⟩
  · simpa using ht _ hx k⁻¹
  have hh : ((↑) ⁻¹' D) ∈ 𝓝 (1 : P) := by
    apply continuous_subtypeVal.continuousAt.preimage_mem_nhds
    exact mem_of_superset h1 (fun y hy ↦ ⟨y,hy,_,Set.mem_range_self 1,by simp⟩)
  exact ((isOpen_interior.measure_pos dp
    ⟨1,mem_interior_iff_mem_nhds.mpr hh⟩).trans_le (measure_mono interior_subset)).ne'

end Iwasawa
end Compact
end BMSZ.Analysis.OpenCell
