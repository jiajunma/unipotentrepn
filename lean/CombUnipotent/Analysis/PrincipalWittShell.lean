import CombUnipotent.Analysis.PrincipalWittMoment

/-!
# Integrating out the Heisenberg horizontal radius
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Polar
open Real MeasureTheory Set
open scoped ENNReal

theorem speed_image : speed '' Ici 0 = Ici 2 := by
  ext s
  constructor
  · rintro ⟨t,_,rfl⟩
    exact speed_lower t
  · intro h
    have hs : 2 ≤ s := h
    let t := radius (√(s^2-4))
    have ht : chord t = √(s^2-4) := chord_radius _
    refine ⟨t,mem_Ici.mpr (chord_nonneg.mp (by rw [ht]; exact sqrt_nonneg _)),?_⟩
    apply (sq_eq_sq₀ (speed_pos _).le (by linarith)).mp
    rw [speed_sq,ht,sq_sqrt (by nlinarith : 0 ≤ s^2 - 4)]
    ring

theorem substitute_speed (F : ℝ → ℝ≥0∞) :
    (∫⁻ v in Ici (2:ℝ), F v) =
      ∫⁻ T in Ici (0:ℝ), ENNReal.ofReal (chord T) * F (speed T) := by
  rw [← speed_image,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici
    (fun T _ ↦ (speed_deriv T).hasDerivWithinAt) speed_strict.injOn]
  refine setLIntegral_congr_fun measurableSet_Ici (fun T hT ↦ ?_)
  rw [abs_of_nonneg (chord_nonneg.mpr hT)]

theorem fold_moment (F : ℝ → ℝ≥0∞) :
    (∫⁻ v, shellMoment v * F v) =
      ENNReal.ofReal (1/12) * ∫⁻ u in Ici (0:ℝ), ENNReal.ofReal (u^4) * F (√(4+u^2)) := by
  have h₀ (v : ℝ) (hv : v ∉ Ici (2:ℝ)) : shellMoment v = 0 := by
    have h (t : ℝ) : ENNReal.ofReal (hollow v t) = 0 := ENNReal.ofReal_eq_zero.mpr
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        (sub_nonpos.mpr ((le_of_not_ge hv).trans (speed_lower _))))
    simp [shellMoment,h]
  rw [← setLIntegral_eq_of_support_subset (s := Ici 2) (by
    intro v he; by_contra h; exact he (by simp [h₀ v h])),
    substitute_speed,substitute_pos (fun u ↦ ENNReal.ofReal (u^4) * F (√(4+u^2))),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ici (fun T hT ↦ ?_)
  have h := chord_nonneg.mpr hT
  have hp := speed_pos T
  rw [moment_speed hT,← speed_sq,sqrt_sq hp.le,← mul_assoc,
    ← ENNReal.ofReal_mul h,← mul_assoc (ENNReal.ofReal (speed _)),
    ← ENNReal.ofReal_mul hp.le,← mul_assoc,← ENNReal.ofReal_mul (by norm_num)]
  ring_nf

def shellShift (t u : ℝ) := speed t + u^2/2

theorem shift_image (t : ℝ) : shellShift t '' Ici 0 = Ici (speed t) := by
  ext x
  constructor
  · rintro ⟨u,_,rfl⟩
    exact mem_Ici.mpr (le_add_of_nonneg_right (by positivity))
  · intro hx
    have h : 0 ≤ 2*(x-speed t) := by have : speed t ≤ x := hx; linarith
    exact ⟨√(2*(x-speed t)),mem_Ici.mpr (sqrt_nonneg _),
      by rw [shellShift,sq_sqrt h]; ring⟩

theorem shift_substitute (t : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ v in Ici (speed t), F v) =
      ∫⁻ u in Ici (0:ℝ), ENNReal.ofReal u * F (shellShift t u) := by
  have hd (u : ℝ) : HasDerivAt (shellShift t) u u := by
    have h := ((hasDerivAt_pow 2 u).div_const 2).const_add (speed t)
    convert h using 1
    · rfl
    norm_num
  have hs : StrictMonoOn (shellShift t) (Ici 0) := by
    intro a ha b _ he
    exact add_lt_add_right (div_lt_div_of_pos_right
      (pow_lt_pow_left₀ he (mem_Ici.mp ha) (by decide : 2 ≠ 0)) (by norm_num : (0:ℝ) < 2)) _
  rw [← shift_image,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici
    (fun T _ ↦ (hd T).hasDerivWithinAt) hs.injOn]
  refine setLIntegral_congr_fun measurableSet_Ici (fun T hT ↦ ?_)
  rw [abs_of_nonneg (mem_Ici.mp hT)]

end BMSZ.Analysis.Principal.Model.Polar
