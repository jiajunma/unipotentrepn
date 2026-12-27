import CombUnipotent.Analysis.PrincipalWittSix

/-! # The density of the rank-one quaternionic source in AN coordinates -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Polar
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal

def sourceDistance (t : ℝ) (x : Coord 4) (z : ℝ) := radius (combined t x z)

theorem sourceDistance_cont :
    Continuous (fun p : (ℝ × Coord 4) × ℝ ↦ sourceDistance p.1.1 p.1.2 p.2) := by
  unfold sourceDistance
  apply radius_cont.comp
  unfold combined speed centerLen sqLen
  fun_prop

theorem sourceDistance_nonneg (t : ℝ) (x : Coord 4) (z : ℝ) : 0 ≤ sourceDistance t x z := by
  rw [← chord_nonneg,sourceDistance,chord_radius]
  exact sqrt_nonneg _

theorem sourceDistance_sq (t : ℝ) (x : Coord 4) (z : ℝ) :
    chord (sourceDistance t x z) ^ 2 =
      (speed t + exp t * sqLen x / 2)^2 - 4 + (exp t * z)^2 := by
  have h : 0 ≤ exp t * sqLen x / 2 :=
    div_nonneg (mul_nonneg (exp_pos _).le (sqLen_nonneg _)) (by norm_num)
  have hs := pow_le_pow_left₀ (speed_pos t).le (le_add_of_nonneg_right h) 2
  rw [sourceDistance,chord_radius,combined,centerLen,sq_sqrt]
  nlinarith [sq_nonneg (chord t),sq_nonneg (exp t * z),speed_sq t]

def sourceFactor : ℝ :=
  (volume.real (ball 4 1) * 8 * (1/12) * volume.real (ball 6 1) * 192) /
    (volume.real (ball 5 1) * 5)

theorem real_ball_pos (d : ℕ) : 0 < volume.real (ball d 1) :=
  ENNReal.toReal_pos (ball_pos d).ne' (ball_compact d).measure_lt_top.ne

theorem sourceFactor_pos : 0 < sourceFactor := by
  have := real_ball_pos 4
  have := real_ball_pos 5
  have := real_ball_pos 6
  unfold sourceFactor
  positivity

theorem cancel_fifth :
    coefficient₅ * ENNReal.ofReal sourceFactor =
      fiberConstant * volume (ball 6 1) * ENNReal.ofReal 192 := by
  let A := volume.real (ball 4 1) * 8 * (1/12) * volume.real (ball 6 1) * 192
  let B := volume.real (ball 5 1) * 5
  have hB : 0 < B := mul_pos (real_ball_pos _) (by norm_num)
  have hb : coefficient₅ = ENNReal.ofReal B := by
    unfold B
    rw [coefficient₅,ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal (ball_compact _).measure_lt_top.ne]
  rw [hb,← ENNReal.ofReal_mul hB.le,show B * sourceFactor = A from mul_div_cancel₀ A hB.ne']
  unfold A fiberConstant
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ volume.real (ball 4 1) * 8 * (1/12) *
      volume.real (ball 6 1)),ENNReal.ofReal_mul
    (by positivity : 0 ≤ volume.real (ball 4 1) * 8 * (1/12)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ volume.real (ball 4 1) * 8),
    ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal (ball_compact _).measure_lt_top.ne]

theorem source_jacobian (t : ℝ) :
    ENNReal.ofReal (speed t) * density 6 (chord t) =
      ENNReal.ofReal 192 * ENNReal.ofReal (sinh t^4*sinh (2*t)) := by
  rw [density,← ENNReal.ofReal_mul (speed_pos _).le,
    ← ENNReal.ofReal_mul (by norm_num),double_sinh,sinh_eq]
  congr 1
  norm_num [chord]
  ring

theorem source_formula (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ t, ∫⁻ x : Coord 4, ∫⁻ z, F (sourceDistance t x z)) =
      ENNReal.ofReal sourceFactor *
        ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (sinh t^4*sinh (2*t)) * F t := by
  have h := combined_six (F ∘ radius) (hF.comp radius_cont.measurable)
  rw [radial _ _ (hF.comp radius_cont.measurable),substitute_pos] at h
  have hp : coefficient₅ ≠ 0 :=
    mul_ne_zero (ball_pos _).ne' (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 5)).ne'
  have hn : coefficient₅ ≠ ⊤ := ENNReal.mul_ne_top (ball_compact _).measure_lt_top.ne
    ENNReal.ofReal_ne_top
  apply (ENNReal.mul_right_inj hp hn).mp
  refine h.trans ?_
  have hj (t : ℝ) (_ht : t ∈ Ici (0:ℝ)) :
      ENNReal.ofReal (speed t) * (density 6 (chord t) * (F ∘ radius) (chord t)) =
      ENNReal.ofReal 192 * (ENNReal.ofReal (sinh t^4*sinh (2*t)) * F t) := by
    rw [Function.comp_apply,radius_chord,← mul_assoc,source_jacobian t,mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ici hj,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc coefficient₅,cancel_fifth]
  simp only [mul_assoc]

end BMSZ.Analysis.Principal.Model.Polar
