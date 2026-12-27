import CombUnipotent.Analysis.OpenCellCompactIwasawaTranslate

/-! # Iwasawa integration from Haar invariance and the modular character -/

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
  (R : Flag P p i δ) {dp : Measure P} {dj : Measure J}
  [dp.IsMulLeftInvariant] [SFinite dp] (hm : Modulus δ dp)
  (dk : Measure K) [dk.IsMulLeftInvariant] [dk.IsMulRightInvariant] [SFinite dk]
  (dj : Measure J) [dj.IsMulLeftInvariant] [dj.IsMulRightInvariant] [SFinite dj]
include R

omit [SFinite dj] in
theorem swap (z : P × K) {C F : J → ℝ≥0∞} (hc : Measurable C) (hf : Measurable F) :
    (∫⁻ x, C x * F (act i z x) ∂dj) = ∫⁻ x, C (rev i z x) * F x ∂dj := by
  have h : Measurable (fun x ↦ C (rev i z x) * F x) :=
    (hc.comp ((rev_meas R).comp (measurable_const.prodMk measurable_id))).mul hf
  have e := (measurePreserving_mul_right dj (i z.2)).comp (measurePreserving_mul_left dj (z.1 : J))
  simpa only [act,rev,Function.comp_apply,map_inv,← mul_assoc,inv_mul_cancel,one_mul,
    mul_inv_cancel_right] using e.lintegral_comp h

include hm

theorem comparison {C F : J → ℝ≥0∞} (hc : Measurable C) (hf : Measurable F) :
    (∫⁻ x, C x * (δ x : ℝ≥0∞) ∂dj) * (∫⁻ z, F (act i z 1) ∂dp.prod dk) =
      (∫⁻ x, F x ∂dj) * ∫⁻ z, C (rev i z 1) ∂dp.prod dk := by
  have hu : Measurable (fun z : (P × K) × J ↦ C z.2 * F (act i z.1 z.2)) :=
    (hc.comp measurable_snd).mul (hf.comp (act_meas R))
  have hv : Measurable (fun z : (P × K) × J ↦ C (rev i z.1 z.2) * F z.2) :=
    (hc.comp (rev_meas R)).mul (hf.comp measurable_snd)
  have hw : Measurable fun x ↦ C x * (δ x : ℝ≥0∞) :=
    hc.mul (by simp only [ENNReal.coe_nnreal_eq]; exact R.multiplier.measurable.coe_nnreal_real.ennreal_ofReal)
  calc
    _ = ∫⁻ x, ∫⁻ z, C x * F (act i z x) ∂dp.prod dk ∂dj := by
      rw [← lintegral_mul_const _ hw]
      apply lintegral_congr
      intro x
      rw [lintegral_const_mul _ (f := fun z ↦ F (act i z x))
        (hf.comp ((act_meas R).comp (measurable_id.prodMk measurable_const))),
        act_lintegral R hm dk x hf,mul_assoc]
    _ = ∫⁻ z, ∫⁻ x, C x * F (act i z x) ∂dj ∂dp.prod dk :=
      (lintegral_lintegral_swap hu.aemeasurable).symm
    _ = ∫⁻ z, ∫⁻ x, C (rev i z x) * F x ∂dj ∂dp.prod dk :=
      lintegral_congr fun z ↦ swap R dj z hc hf
    _ = ∫⁻ x, ∫⁻ z, C (rev i z x) * F x ∂dp.prod dk ∂dj :=
      lintegral_lintegral_swap hv.aemeasurable
    _ = _ := by
      rw [← lintegral_mul_const _ hf]
      apply lintegral_congr
      intro x
      rw [lintegral_mul_const _ (f := fun z ↦ C (rev i z x))
        (hc.comp ((rev_meas R).comp (measurable_id.prodMk measurable_const))),
        rev_lintegral R dp dk x hc,mul_comm]

end Iwasawa
end Compact
end BMSZ.Analysis.OpenCell
