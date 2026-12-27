import CombUnipotent.Analysis.OpenCellCompactIwasawaLift

/-! # Lifting the measure identity along compact fibres -/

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
variable (R : Flag P p i δ) {s : Ω → K} (hs : ∀ x, p (i (s x)) = x)
variable [BorelSpace K] [SecondCountableTopology K] [IsTopologicalGroup K]
  [MeasurableSpace Ω] [BorelSpace Ω] [IsTopologicalGroup J]
  (h : Measurable s) (dk : Measure K) [dk.IsMulLeftInvariant] [SFinite dk]
  {f : K → ℝ≥0∞}
include R h

def average (p : J → Ω) (i : K →* J) (s : Ω → K) (dk : Measure K) (f : K → ℝ≥0∞)
    (x : Ω) : ℝ≥0∞ := ∫⁻ l, f ((residual p i s l)⁻¹ * s x) ∂dk

omit [IsTopologicalGroup J] [dk.IsMulLeftInvariant] in
theorem average_meas (hf : Measurable f) : Measurable (average p i s dk f) := by
  have hm : Measurable fun y : Ω × K ↦ f ((residual p i s y.2)⁻¹ * s y.1) :=
    hf.comp (((residual_meas R h).comp measurable_snd).inv.mul (h.comp measurable_fst))
  exact hm.lintegral_prod_right'

include hs

omit [IsTopologicalGroup J] [SFinite dk] in
theorem average_apply (hf : Measurable f) (g : J) (k : K) :
    average p i s dk f (p (i k*g)) =
      ∫⁻ l, f ((residual p i s l)⁻¹ * move p i s g k) ∂dk := by
  have hm : Measurable fun l ↦ f ((residual p i s l)⁻¹ * move p i s g k) :=
    hf.comp ((residual_meas R h).inv.mul measurable_const)
  simpa only [average,move,residual_mul R (residual_mem R hs k),mul_inv_rev,mul_assoc,
    inv_mul_cancel_left] using
    (measurePreserving_mul_left dk (residual p i s k)).lintegral_comp hm

omit h hs [SecondCountableTopology K] [MeasurableSpace Ω] [BorelSpace Ω]
  [SFinite dk] [dk.IsMulLeftInvariant] [IsTopologicalGroup K] in
theorem delta_meas (g : J) : Measurable fun k ↦ (δ (i k*g) : ℝ≥0∞) := by
  simp only [ENNReal.coe_nnreal_eq]
  exact (R.multiplier.comp (R.compact.mul continuous_const)).measurable.coe_nnreal_real.ennreal_ofReal

theorem lifted (hf : Measurable f) (g : J) :
    (∫⁻ k, (δ (i k*g) : ℝ≥0∞) * average p i s dk f (p (i k*g)) ∂dk) =
      (∫⁻ k, (δ (i k*g) : ℝ≥0∞) * f (move p i s g k) ∂dk) * dk Set.univ := by
  have hu : Measurable (fun y : K × K ↦ (δ (i y.1*g) : ℝ≥0∞) *
      f ((residual p i s y.2)⁻¹ * move p i s g y.1)) :=
    ((delta_meas R g).comp measurable_fst).mul (hf.comp
      (((residual_meas R h).comp measurable_snd).inv.mul ((move_meas R h g).comp measurable_fst)))
  calc
    _ = ∫⁻ k, ∫⁻ l, (δ (i k*g) : ℝ≥0∞) *
        f ((residual p i s l)⁻¹ * move p i s g k) ∂dk ∂dk := by
      apply lintegral_congr
      intro k
      rw [average_apply R hs h dk hf,
        lintegral_const_mul _ (f := fun l ↦ f ((residual p i s l)⁻¹ * move p i s g k))
          (hf.comp ((residual_meas R h).inv.mul measurable_const))]
    _ = ∫⁻ l, ∫⁻ k, (δ (i k*g) : ℝ≥0∞) *
        f ((residual p i s l)⁻¹ * move p i s g k) ∂dk ∂dk :=
      lintegral_lintegral_swap hu.aemeasurable
    _ = _ := by
      rw [← lintegral_const (μ := dk)]
      apply lintegral_congr
      intro l
      have hl : i (residual p i s l)⁻¹ ∈ P := by
        rw [map_inv]; exact P.inv_mem (residual_mem R hs _)
      have hm : Measurable (fun k ↦ (δ (i k*g) : ℝ≥0∞) * f (move p i s g k)) :=
        (delta_meas R g).mul (hf.comp (move_meas R h g))
      simpa only [invariant R hl,move_mul R hl] using
        (measurePreserving_mul_left dk (residual p i s l)⁻¹).lintegral_comp hm

end Iwasawa
end Compact
end BMSZ.Analysis.OpenCell
