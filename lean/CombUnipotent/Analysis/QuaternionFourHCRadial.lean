import CombUnipotent.Analysis.QuaternionFourHCSlice

/-! # Two logarithms from the two quaternionic radial variables -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour.Tube
open Real Set MeasureTheory Polar WallHC
open QMat (H pack)
open scoped ENNReal InnerProductSpace

def cutoff (t : ℝ) (r : ℝ) := ENNReal.ofReal (r^2 * (r^2 + shift t))⁻¹

def clipped (t : ℝ) := (Icc 0 1).indicator (cutoff t)
def radial (t : ℝ) (u : H) := clipped t ‖u‖

theorem clipped_meas (t : ℝ) : Measurable (clipped t) := by
  apply Measurable.indicator _ measurableSet_Icc
  unfold cutoff
  fun_prop

theorem radial_meas (t : ℝ) : Measurable (radial t) := (clipped_meas _).comp measurable_norm

theorem density_bound (t r : ℝ) :
    Polar.density 4 r * clipped t r ≤ ENNReal.ofReal 8 * half t r := by
  by_cases h : r ∈ Icc (0:ℝ) 1
  · rw [clipped,indicator_of_mem h,half,indicator_of_mem h,cutoff,Polar.density]
    simp only [Nat.cast_ofNat,show 4-1=(3:ℕ) from rfl]
    obtain ⟨hr,hr'⟩ := h
    have hs := shift_pos t
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    unfold WallHC.kernel
    rcases hr.eq_or_lt with h₀|h₀
    · subst r
      simp only [zero_pow (by decide : 3 ≠ 0),mul_zero,zero_mul]
      positivity
    · field_simp
      nlinarith [mul_le_of_le_one_right hs.le hr',sq_nonneg r]
  · simp only [clipped,half,indicator_of_notMem h,mul_zero,le_refl]

theorem norm_eq (x : H) : ‖x‖ = len x.ofLp := by
  rw [← sqrt_sq (norm_nonneg x),← real_inner_self_eq_norm_sq,PiLp.inner_apply,len,sqLen]
  simp [sq]

def radialConstant : ℝ := (volume (ball 4 1)).toReal * 32

theorem radial_pos : 0 < radialConstant := by
  exact mul_pos (ENNReal.toReal_pos (ball_pos 4).ne' (ball_compact 4).measure_lt_top.ne)
    (by norm_num)

theorem radial_bound {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ u : H, radial t u) ≤ ENNReal.ofReal (radialConstant * (1+t)) := by
  have hp : MeasurePreserving (@WithLp.ofLp 2 (Fin 4 → ℝ)) :=
    PiLp.volume_preserving_ofLp _
  have he : (∫⁻ u : H, radial t u) = ∫⁻ z : Coord 4, clipped t (len z) := by
    refine Eq.trans ?_ (hp.lintegral_comp ((clipped_meas t).comp len_cont.measurable))
    exact lintegral_congr fun u ↦ congrArg (clipped t) (norm_eq u)
  rw [he,Polar.radial 4 _ (clipped_meas t)]
  have hu : (∫⁻ r in Ici 0, Polar.density 4 r * clipped t r) ≤
      ENNReal.ofReal 8 * ENNReal.ofReal (4*(1+t)) := by
    refine (lintegral_mono (μ := volume.restrict (Ici 0)) (density_bound t)).trans ?_
    rw [lintegral_const_mul _ (half_meas _)]
    exact mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans (half_bound ht)) _
  refine (mul_le_mul_right hu _).trans_eq ?_
  rw [radialConstant,mul_assoc,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ball_compact 4).measure_lt_top.ne,← ENNReal.ofReal_mul (by norm_num)]
  congr 2
  ring

theorem shifted_pair {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    ((a^2+shift t)^2)⁻¹ * (max a c ^ 4)⁻¹ ≤
    (a^2 * (a^2 + shift t))⁻¹ * (c^2 * (c^2 + shift t))⁻¹ := by
  have hp := shift_pos t
  rw [← mul_inv,← mul_inv,inv_eq_one_div,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  rcases le_total a c with h|h
  · rw [max_eq_right h]
    have h' : a^2 * (c^2 + shift t) ≤ (a^2 + shift t) * c^2 := by
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le h 2) hp.le]
    convert mul_le_mul_of_nonneg_right h' (show 0 ≤ (a^2+shift t)*c^2 from by positivity)
      using 1 <;> ring
  · rw [max_eq_left h]
    have h' := pow_le_pow_left₀ hc.le h 2
    have hi := mul_le_mul h' (add_le_add h' (le_refl (shift t))) (by positivity) (by positivity)
    convert mul_le_mul_of_nonneg_left hi (show 0 ≤ a^2*(a^2+shift t) from by positivity)
      using 1
    ring

end BMSZ.Analysis.Principal.Model.QFour.Tube
