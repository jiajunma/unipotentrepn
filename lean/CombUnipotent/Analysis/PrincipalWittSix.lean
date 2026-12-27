import CombUnipotent.Analysis.PrincipalWittHorizontal

/-!
# Reduction to six Euclidean variables
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Polar
open Real MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

def centerLen (v z : ℝ) := √(v^2-4+z^2)
def central (F : ℝ → ℝ≥0∞) (v : ℝ) := ∫⁻ z, F (centerLen v z)
def coefficient₅ := volume (ball 5 1) * ENNReal.ofReal 5

theorem central_meas {F : ℝ → ℝ≥0∞} (hF : Measurable F) : Measurable (central F) :=
  (hF.comp (show Measurable (fun p : ℝ × ℝ ↦ centerLen p.1 p.2) by
    unfold centerLen; fun_prop)).lintegral_prod_right'

theorem six (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : Coord 5, central F (√(4+sqLen x))) =
      ∫⁻ x : Coord 6, F (len x) := by
  have he (x : Coord 5) (z : ℝ) : centerLen (√(4+sqLen x)) z = stretch z x := by
    rw [centerLen,sq_sqrt (add_nonneg (by norm_num) (sqLen_nonneg _)),stretch]
    ring_nf
  have hs := split (0 : Fin (5+1)) 0 F hF
  simp only [multiplier,zero_mul,add_zero,ENNReal.ofReal_one,one_mul] at hs
  unfold central
  simp_rw [he]
  rw [lintegral_lintegral_swap]
  · exact hs.symm
  · exact (hF.comp (stretch_cont.comp (continuous_snd.prodMk continuous_fst)).measurable).aemeasurable

def combined (t : ℝ) (x : Coord 4) (z : ℝ) :=
  centerLen (speed t + exp t * sqLen x / 2) (exp t * z)

theorem rescale {n : ℕ} (s : ℝ) (F : Coord n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (exp s • x)) = ENNReal.ofReal (exp (-(n*s))) * ∫⁻ x, F x := by
  rw [← lintegral_map hF (measurable_const_smul (exp s)),
    Measure.map_addHaar_smul _ (exp_pos _).ne',lintegral_smul_measure,
    abs_of_pos (by positivity),← exp_natCast_mul,← exp_neg]
  simp [Coord,smul_eq_mul]

theorem center_rescale (t v : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F (centerLen v (exp t * z))) =
      ENNReal.ofReal (exp (-t)) * central F v := by
  have h : Measurable (fun z ↦ F (centerLen v z)) :=
    hF.comp (show Measurable (centerLen v) by unfold centerLen; fun_prop)
  have hs : Measurable (fun z : ℝ ↦ exp t * z) := measurable_const_mul _
  rw [← lintegral_map h hs]
  change (∫⁻ z : ℝ, _ ∂Measure.map (exp t • ·) (volume : Measure ℝ)) = _
  rw [Measure.map_addHaar_smul _ (exp_pos _).ne',lintegral_smul_measure,
    abs_of_pos (by positivity),← exp_natCast_mul,← exp_neg]
  simp [central,smul_eq_mul]

theorem scaled_four (t : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : Coord 4, ∫⁻ z, F (combined t x z)) =
      ENNReal.ofReal (exp (-(3*t))) * ∫⁻ x : Coord 4, central F (horizontal t x) := by
  have hs (x : Coord 4) :
      speed t + exp t * sqLen x / 2 = horizontal t (exp (t/2) • x) := by
    have he : exp (t/2)^2 = exp t := by rw [sq,← exp_add];ring_nf
    simp only [horizontal,sqLen,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,he]
  have hm : Measurable (fun x ↦ central F (horizontal t x)) :=
    (central_meas hF).comp (show Measurable (horizontal t) by unfold horizontal sqLen; fun_prop)
  unfold combined
  simp_rw [center_rescale _ _ F hF,hs]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,rescale _ _ hm,
    ← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  norm_num
  ring_nf

theorem combined_six (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    coefficient₅ * (∫⁻ t, ∫⁻ x : Coord 4, ∫⁻ z, F (combined t x z)) =
      fiberConstant * ∫⁻ x : Coord 6, F (len x) := by
  simp_rw [scaled_four _ F hF]
  rw [horizontal_integral _ (central_meas hF),← six F hF,fifth _ (central_meas hF),
    coefficient₅,mul_left_comm]

end BMSZ.Analysis.Principal.Model.Polar
