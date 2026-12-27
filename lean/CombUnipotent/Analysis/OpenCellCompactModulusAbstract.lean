import CombUnipotent.Analysis.OpenCellCompactModulusTest

/-! # Bi-invariance of a right invariant integral on a unimodular group -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
namespace Modulus
variable {Y H : Type*} [MeasurableSpace Y] [Group H] [MeasurableSpace H]
  [MeasurableInv H] [MeasurableMul₂ H] {u : Y → H} {w : Y → ℝ≥0∞}
  (du : Measure Y) [SFinite du] (dh : Measure H) [SFinite dh]
  [dh.IsMulLeftInvariant] [dh.IsMulRightInvariant]
  (hu : Measurable u) (hw : Measurable w)
  (hR : ∀ g : H, ∀ f : H → ℝ≥0∞, Measurable f →
    (∫⁻ y, w y * f (u y*g) ∂du) = ∫⁻ y, w y * f (u y) ∂du)
include hu hw hR

theorem compare {F C : H → ℝ≥0∞} (hf : Measurable F) (hc : Measurable C) :
    (∫⁻ y, w y * F (u y) ∂du) * (∫⁻ x, C x ∂dh) =
      (∫⁻ y, w y * C (u y) ∂du) * ∫⁻ x, F x⁻¹ ∂dh := by
  have h₁ : Measurable fun z : Y × H ↦ w z.1 * F (u z.1) * C (u z.1 * z.2) :=
    ((hw.mul (hf.comp hu)).comp measurable_fst).mul
      (hc.comp ((hu.comp measurable_fst).mul measurable_snd))
  have h₂ : Measurable fun z : H × Y ↦ w z.2 * C (u z.2) * F (u z.2 * z.1⁻¹) :=
    ((hw.mul (hc.comp hu)).comp measurable_snd).mul
      (hf.comp ((hu.comp measurable_snd).mul measurable_fst.inv))
  calc
    _ = ∫⁻ y, ∫⁻ x, w y * F (u y) * C (u y*x) ∂dh ∂du := by
      rw [← lintegral_mul_const _ (f := fun y ↦ w y * F (u y)) (hw.mul (hf.comp hu))]
      apply lintegral_congr
      intro y
      rw [lintegral_const_mul _ (f := fun x ↦ C (u y*x))
        (hc.comp (measurable_const.mul measurable_id)),
        (measurePreserving_mul_left dh (u y)).lintegral_comp hc]
    _ = ∫⁻ x, ∫⁻ y, w y * F (u y) * C (u y*x) ∂du ∂dh :=
      lintegral_lintegral_swap h₁.aemeasurable
    _ = ∫⁻ x, ∫⁻ y, w y * C (u y) * F (u y*x⁻¹) ∂du ∂dh := by
      apply lintegral_congr
      intro x
      have hm : Measurable (fun z ↦ F z * C (z*x)) :=
        hf.mul (hc.comp (measurable_id.mul measurable_const))
      simpa only [inv_mul_cancel,mul_one,mul_assoc,mul_comm,mul_left_comm] using (hR x⁻¹ _ hm).symm
    _ = ∫⁻ y, ∫⁻ x, w y * C (u y) * F (u y*x⁻¹) ∂dh ∂du :=
      lintegral_lintegral_swap h₂.aemeasurable
    _ = _ := by
      rw [← lintegral_mul_const _ (f := fun y ↦ w y * C (u y)) (hw.mul (hc.comp hu))]
      apply lintegral_congr
      intro y
      rw [lintegral_const_mul _ (f := fun x ↦ F (u y*x⁻¹))
        (hf.comp (measurable_const.mul measurable_inv))]
      congr 1
      simpa only [Function.comp_apply,mul_inv_rev,inv_inv] using
        (measurePreserving_mul_right dh (u y)⁻¹).lintegral_comp (hf.comp measurable_inv)

include dh in
theorem left (h : ∃ D, MeasurableSet D ∧ dh D ≠ 0 ∧ dh D ≠ ⊤)
    (r : H) {F : H → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ y, w y * F (r*u y) ∂du) = ∫⁻ y, w y * F (u y) ∂du := by
  obtain ⟨D,hD,hn,ht⟩ := h
  let C := D.indicator (1 : H → ℝ≥0∞)
  have hc : Measurable C := measurable_const.indicator hD
  have hm : Measurable fun z ↦ F (r*z) := hf.comp (measurable_const.mul measurable_id)
  have e : (∫⁻ x, F (r*x⁻¹) ∂dh) = ∫⁻ x, F x⁻¹ ∂dh := by
    simpa only [Function.comp_apply,mul_inv_rev,inv_inv] using
      (measurePreserving_mul_right dh r⁻¹).lintegral_comp (hf.comp measurable_inv)
  have hs : (∫⁻ x, C x ∂dh) = dh D := lintegral_indicator_one hD
  rw [← hs] at hn ht
  apply (ENNReal.mul_left_inj hn ht).mp
  rw [compare du dh hu hw hR hm hc,compare du dh hu hw hR hf hc,e]

end Modulus
end Compact
end BMSZ.Analysis.OpenCell
