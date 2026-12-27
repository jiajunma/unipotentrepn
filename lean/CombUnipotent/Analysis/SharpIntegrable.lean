import CombUnipotent.Analysis.SharpDecay

/-! # Sharp two-variable absolute integrability, with arbitrary polynomial factors -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

variable {a b D E : ℝ} {S T : Signature}
open scoped ENNReal

def weighted (S T : Signature) (a b D E : ℝ) (k l : ℕ) (z : Pair S T) :=
  poly k z.1 * poly l z.2 * kernel S T a b D E z

theorem weighted_measurable (S T : Signature) (a b D E : ℝ) (k l : ℕ) :
    Measurable (weighted S T a b D E k l) := by
  have h : Continuous fun z : Pair S T ↦ poly k z.1 * poly l z.2 := by
    unfold poly mass
    fun_prop
  exact h.measurable.mul (kernel_measurable _ _ _ _ _ _)

theorem weighted_nonneg (S T : Signature) (a b D E : ℝ) (k l : ℕ) (z : Pair S T) :
    0 ≤ weighted S T a b D E k l z :=
  mul_nonneg (mul_nonneg (poly_nonneg _ _) (poly_nonneg _ _)) (kernel_nonneg _ _ _ _ _ _ _)

theorem weighted_ge (S T : Signature) (a b D E : ℝ) (k l : ℕ) (z : Pair S T) :
    kernel S T a b D E z ≤ weighted S T a b D E k l z := by
  apply le_mul_of_one_le_left (kernel_nonneg _ _ _ _ _ _ _)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (mass_nonneg _)))
    (one_le_pow₀ (le_add_of_nonneg_right (mass_nonneg _)))

theorem Margins.integrable (h : Margins S T a b D E) (ha : 0 < a) (hb : 0 ≤ b) (k l : ℕ) :
    Integrable (weighted S T a b D E k l) (volume.prod volume) := by
  obtain ⟨ε,hε,he⟩ := h.decay ha hb
  apply ((poly_exp_integrable k hε S.rank).mul_prod (poly_exp_integrable l hε T.rank)).mono'
    (weighted_measurable _ _ _ _ _ _ k l).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun z ↦ ?_
  rw [Real.norm_of_nonneg (weighted_nonneg _ _ _ _ _ _ _ _ _)]
  exact (mul_le_mul_of_nonneg_left ((kernel_le _ _ _ _ _ _ _).trans (exp_le_exp.mpr (he z)))
    (mul_nonneg (poly_nonneg k z.1) (poly_nonneg l z.2))).trans_eq (by
      rw [mul_add,Real.exp_add]; ring)

theorem weighted_iff (S T : Signature) (ha : 0 < a) (hb : 0 ≤ b) (D E : ℝ) (k l : ℕ) :
    Integrable (weighted S T a b D E k l) (volume.prod volume) ↔ Margins S T a b D E := by
  refine ⟨fun h ↦ necessary ha hb ?_,fun h ↦ h.integrable ha hb k l⟩
  have hm := h.aestronglyMeasurable
  have hf := (lintegral_ofReal_ne_top_iff_integrable hm
    (Filter.Eventually.of_forall (weighted_nonneg S T a b D E k l))).mpr h
  exact ne_top_of_le_ne_top hf (lintegral_mono fun z ↦
    ENNReal.ofReal_le_ofReal (weighted_ge S T a b D E k l z))

theorem kernel_iff (S T : Signature) (ha : 0 < a) (hb : 0 ≤ b) (D E : ℝ) :
    Integrable (kernel S T a b D E) (volume.prod volume) ↔ Margins S T a b D E := by
  simpa only [show weighted S T a b D E 0 0 = kernel S T a b D E by
    ext; simp [weighted,poly]] using weighted_iff S T ha hb D E 0 0

end BMSZ.Analysis.Sharp
