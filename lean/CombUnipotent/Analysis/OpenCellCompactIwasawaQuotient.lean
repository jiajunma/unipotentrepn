import CombUnipotent.Analysis.OpenCellCompactIwasawaRight

/-! # The right Jacobian on the quotient by the parabolic -/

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
variable [CompactSpace K] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [IsFiniteMeasureOnCompacts dp] [dp.IsOpenPosMeasure]

include hm

omit [dp.IsMulLeftInvariant] [SFinite dp] [IsFiniteMeasureOnCompacts dp]
  [dp.IsOpenPosMeasure] [IsTopologicalGroup K] [BorelSpace K] [SecondCountableTopology K]
  [MeasurableSpace K] [CompactSpace K] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [T2Space J] [WeaklyLocallyCompactSpace J] [SecondCountableTopology J] in
theorem evaluate {D : Set J} (hd : MeasurableSet D) (hi : ∀ x k, x * i k ∈ D ↔ x ∈ D)
    (F : Ω → ℝ≥0∞) (x : J) :
    (∫⁻ t : P, D.indicator (F ∘ p) (t * x) ∂dp) =
      dp ((↑) ⁻¹' D) * ((δ x : ℝ≥0∞) * F (p x)) := by
  let r := ((↑) : P → J) ⁻¹' D
  have hr : MeasurableSet r := hd.preimage measurable_subtypeVal
  obtain ⟨a,k,e,ha⟩ := R.decompose x
  have h (t : P) : D.indicator (F ∘ p) (t*x) = r.indicator 1 (t*a) * F (p x) := by
    have he : (t*x ∈ D) ↔ t*a ∈ r := by
      rw [e,← mul_assoc,hi]
      rfl
    by_cases h : t*x ∈ D
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (he.mp h),Pi.one_apply,one_mul,
        Function.comp_apply,R.left t.prop]
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt he.mpr h),zero_mul]
  simp_rw [h]
  have h₁ : Measurable (r.indicator (1 : P → ℝ≥0∞)) := measurable_const.indicator hr
  rw [lintegral_mul_const _ (f := fun t ↦ r.indicator 1 (t*a))
    (h₁.comp ((continuous_id.mul continuous_const).measurable)),hm a _ h₁,lintegral_indicator_one hr,ha,
    mul_comm _ (dp r),mul_assoc]

include dj in
theorem quotient (g : J) {F : Ω → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ k, (δ (i k * g) : ℝ≥0∞) * F (p (i k * g)) ∂dk) =
      ∫⁻ k, F (p (i k)) ∂dk := by
  obtain ⟨D,hD,hi,h₁,h₂⟩ := patch R dp
  have h := right R hm dk dj g ((hf.comp R.projection.measurable).indicator hD.measurableSet)
  have e := evaluate R hm hD.measurableSet hi F
  simp_rw [mul_assoc,e,R.one,ENNReal.coe_one,one_mul] at h
  have hδ : Measurable fun k ↦ (δ (i k*g) : ℝ≥0∞) := by
    simp only [ENNReal.coe_nnreal_eq]
    exact (R.multiplier.comp (R.compact.mul continuous_const)).measurable.coe_nnreal_real.ennreal_ofReal
  have hl : Measurable fun k ↦ (δ (i k*g) : ℝ≥0∞) * F (p (i k*g)) :=
    hδ.mul (hf.comp (R.projection.comp (R.compact.mul continuous_const)).measurable)
  have hr : Measurable fun k ↦ F (p (i k)) := hf.comp (R.projection.comp R.compact).measurable
  rw [lintegral_const_mul _ hl,lintegral_const_mul _ hr] at h
  exact (ENNReal.mul_right_inj h₁ h₂).mp h

end Iwasawa
end Compact
end BMSZ.Analysis.OpenCell
