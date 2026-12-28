import CombUnipotent.Theory.WavefrontPatchTarget

/-! # Tonelli and the three density factors on the coordinate rectangle -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical NNReal ENNReal

variable {R Y Z : Type} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure R} {ν : Measure Y} {η : Measure Z} [SFinite μ] [SFinite ν] [SFinite η]

theorem rectangle_tonelli
    (F : R × Y × Z → ℝ≥0∞) (hf : Measurable F) (S : Set Y) (T : Set Z) :
    (∫⁻ p in Set.univ ×ˢ (S ×ˢ T), F p ∂μ.prod (ν.prod η)) =
      ∫⁻ z in T, ∫⁻ y in S, ∫⁻ r, F (r,y,z) ∂μ ∂ν ∂η := by
  rw [← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_univ,
    lintegral_prod_symm _ hf.aemeasurable]
  exact lintegral_prod_symm _ hf.lintegral_prod_left'.aemeasurable

theorem rectangle_factors
    {F : R × Y × Z → ℝ≥0∞} (hf : Measurable F) {w : Y → ℝ} {h : Z → ℝ}
    (hw : Measurable w) (hh : Measurable h) (hh' : ∀ z, 0 ≤ h z)
    (a : ℝ≥0) (S : Set Y) (T : Set Z) :
    (∫⁻ p in Set.univ ×ˢ (S ×ˢ T), F p * ENNReal.ofReal (w p.2.1 * h p.2.2 * a)
      ∂μ.prod (ν.prod η)) =
      ∫⁻ z in T, (∫⁻ y in S, (∫⁻ r, F (r,y,z) ∂a • μ) * ENNReal.ofReal (w y) ∂ν) *
        ENNReal.ofReal (h z) ∂η := by
  have hm : Measurable (fun p : R × Y × Z ↦ F p * ENNReal.ofReal (w p.2.1 * h p.2.2 * a)) := by
    fun_prop
  rw [rectangle_tonelli _ hm]
  apply lintegral_congr
  intro z
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  dsimp only
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul' (show (0 : ℝ) ≤ (a : ℝ) from a.2),ENNReal.ofReal_mul' (hh' z),
    ENNReal.ofReal_coe_nnreal,
    lintegral_smul_measure,ENNReal.smul_def,smul_eq_mul]
  ac_rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
