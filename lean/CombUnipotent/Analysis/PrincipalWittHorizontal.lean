import CombUnipotent.Analysis.PrincipalWittShell

/-!
# Converting four horizontal coordinates and height to a fifth dimension
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Polar
open Real MeasureTheory Set
open scoped ENNReal

def horizontal (t : ℝ) (x : Coord 4) := speed t + sqLen x / 2

theorem horizontal_slice (t : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ENNReal.ofReal (exp (-(3*t))) * (∫⁻ x : Coord 4, F (horizontal t x)) =
      (volume (ball 4 1) * ENNReal.ofReal 8) *
        ∫⁻ v, ENNReal.ofReal (hollow v t) * F v := by
  have he : (fun x : Coord 4 ↦ F (horizontal t x)) = fun x ↦ F (shellShift t (len x)) := by
    funext x
    rw [shellShift,len_sq,horizontal]
  have hm : Measurable (fun s ↦ F (shellShift t s)) :=
    hF.comp (show Measurable (shellShift t) by unfold shellShift; fun_prop)
  have hs : Function.support (fun v ↦ ENNReal.ofReal (hollow v t) * F v) ⊆ Ici (speed t) := by
    intro v hv
    by_contra h
    have hz := ENNReal.ofReal_eq_zero.mpr (show hollow v t ≤ 0 from mul_nonpos_of_nonneg_of_nonpos
      (exp_pos _).le (sub_nonpos.mpr (le_of_not_ge h)))
    exact hv (by simp [hz])
  rw [he,radial 4 _ hm,← setLIntegral_eq_of_support_subset hs,
    shift_substitute t,mul_left_comm _ (volume _),mul_assoc (volume _)]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal 8) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ici (fun s h ↦ ?_)
  have hp := mem_Ici.mp h
  rw [density,hollow,← mul_assoc,← mul_assoc (ENNReal.ofReal s),
    ← mul_assoc (ENNReal.ofReal 8),← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul hp,← ENNReal.ofReal_mul (by norm_num)]
  congr 2
  unfold shellShift
  norm_num
  ring_nf

def fiberConstant := volume (ball 4 1) * ENNReal.ofReal 8 * ENNReal.ofReal (1/12)

theorem horizontal_integral (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ t, ENNReal.ofReal (exp (-(3*t))) * (∫⁻ x : Coord 4, F (horizontal t x))) =
      fiberConstant * ∫⁻ u in Ici (0:ℝ), ENNReal.ofReal (u^4) * F (√(4+u^2)) := by
  have hm : Measurable (Function.uncurry (fun t v ↦ ENNReal.ofReal (hollow v t) * F v)) :=
    (show Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (hollow p.2 p.1)) by
      unfold hollow speed; fun_prop).mul (hF.comp measurable_snd)
  have hl (v : ℝ) : (∫⁻ t, ENNReal.ofReal (hollow v t) * F v) = shellMoment v * F v :=
    lintegral_mul_const _ (by unfold hollow speed; fun_prop)
  simp_rw [horizontal_slice _ F hF]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ball_compact 4).measure_lt_top.ne
    ENNReal.ofReal_ne_top), lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [hl]
  rw [fold_moment,fiberConstant]
  simp only [mul_assoc]

theorem fifth (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : Coord 5, F (√(4+sqLen x))) =
      (volume (ball 5 1) * ENNReal.ofReal 5) *
        ∫⁻ u in Ici (0:ℝ), ENNReal.ofReal (u^4) * F (√(4+u^2)) := by
  have hm : Measurable (fun u : ℝ ↦ F (√(4+u^2))) :=
    hF.comp (show Measurable (fun u : ℝ ↦ √(4+u^2)) by fun_prop)
  have he := radial 5 _ hm
  simp only [len_sq] at he
  rw [he,mul_assoc (volume _),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  apply lintegral_congr
  intro u
  rw [density,ENNReal.ofReal_mul (by positivity),mul_assoc]
  norm_num

end BMSZ.Analysis.Principal.Model.Polar
