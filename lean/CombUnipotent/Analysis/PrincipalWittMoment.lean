import CombUnipotent.Analysis.PrincipalWittConcrete

/-!
# The one-dimensional inner integral for the O*(6) Cartan density
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Polar
open Real MeasureTheory Set
open scoped ENNReal

theorem speed_cont : Continuous speed := by unfold speed; fun_prop

theorem speed_deriv (t : ℝ) : HasDerivAt speed (chord t) t := by
  have h := (Real.hasDerivAt_exp t).add ((hasDerivAt_id' t).neg.exp)
  rw [mul_neg_one,← sub_eq_add_neg] at h
  exact h

theorem speed_abs (t : ℝ) : speed |t| = speed t := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,speed,speed,neg_neg,add_comm]

theorem speed_strict : StrictMonoOn speed (Ici 0) := by
  intro a ha b hb e
  have h : chord a ^ 2 < chord b ^ 2 :=
    pow_lt_pow_left₀ (chord_strict e) (chord_nonneg.mpr ha) (by decide)
  exact (sq_lt_sq₀ (speed_pos _).le (speed_pos _).le).mp (by rw [speed_sq,speed_sq]; linarith)

theorem speed_lower (t : ℝ) : 2 ≤ speed t := by
  have h := speed_strict.monotoneOn (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr (abs_nonneg t))
    (abs_nonneg _)
  rw [speed_abs] at h
  norm_num [speed] at h ⊢
  exact h

theorem speed_le {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    speed t ≤ speed T ↔ t ∈ Icc (-T) T := by
  rw [← speed_abs t,mem_Icc, ← abs_le]
  exact speed_strict.le_iff_le (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr hT)

def hollow (v t : ℝ) := exp (-(3*t)) * (v - speed t)
def anti (v t : ℝ) := -v/3*exp (-(3*t)) + exp (-(2*t))/2 + exp (-(4*t))/4

theorem anti_deriv (v t : ℝ) : HasDerivAt (anti v) (hollow v t) t := by
  have h (a : ℝ) : HasDerivAt (fun x ↦ exp (-(a*x))) (exp (-(a*t))*(-a)) t := by
    simpa using (((hasDerivAt_id' t).const_mul a).neg.exp)
  have e := (((h 3).const_mul (-v/3)).add ((h 2).div_const 2)).add ((h 4).div_const 4)
  convert e using 1
  · rfl
  unfold hollow speed
  rw [mul_sub,mul_add,← exp_add,← exp_add,show -(3*t)+t = -(2*t) by ring,
    show -(3*t)+ -t = -(4*t) by ring]
  ring

theorem anti_diff (T : ℝ) :
    anti (speed T) T - anti (speed T) (-T) = speed T * chord T ^ 3 / 12 := by
  have h : exp T * exp (-T) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have e (a : ℕ) (x : ℝ) : exp (-(a*x)) = exp (-x)^a := by
    rw [← exp_natCast_mul,mul_neg]
  unfold anti speed chord
  simp only [show (3:ℝ) = ↑(3:ℕ) from rfl,show (2:ℝ) = ↑(2:ℕ) from rfl,
    show (4:ℝ) = ↑(4:ℕ) from rfl,e,neg_neg]
  push_cast
  linear_combination (exp T^2 - exp (-T)^2)/2 * h

def shellMoment (v : ℝ) := ∫⁻ t, ENNReal.ofReal (hollow v t)

theorem moment_meas : Measurable shellMoment :=
  (show Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (hollow p.1 p.2)) by
    unfold hollow speed; fun_prop).lintegral_prod_right'

theorem moment_speed {T : ℝ} (hT : 0 ≤ T) :
    shellMoment (speed T) = ENNReal.ofReal (speed T * chord T^3 / 12) := by
  have hc : Continuous (hollow (speed T)) := by unfold hollow speed; fun_prop
  have hi : IntegrableOn (hollow (speed T)) (Icc (-T) T) volume := hc.integrableOn_Icc
  have he : (∫ t in Icc (-T) T, hollow (speed T) t) =
      speed T * chord T ^ 3 / 12 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self hT),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ anti_deriv (speed T) x)
        (hc.intervalIntegrable _ _),anti_diff]
  calc
    _ = ∫⁻ t in Icc (-T) T, ENNReal.ofReal (hollow (speed T) t) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ Icc (-T) T
      · rw [Set.indicator_of_mem ht]
      rw [Set.indicator_of_notMem ht]
      exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos
        (exp_pos _).le (sub_nonpos.mpr (le_of_not_ge (mt (speed_le hT t).mp ht))))
    _ = _ := by
      rw [← he]
      exact (ofReal_integral_eq_lintegral_ofReal hi (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr ((speed_le hT t).mpr ht)))).symm

end BMSZ.Analysis.Principal.Model.Polar
