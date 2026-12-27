import CombUnipotent.Analysis.PrincipalWittFold

/-!
# Rank-one Haar factors for the two quaternionic groups in Proposition 7.4
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Polar
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal

variable {d : ℕ}

/-- The radial parameter of a_t n_z. -/
def distance (t : ℝ) (z : Coord d) := radius (stretch (chord t) (exp t • z))

def factor (d : ℕ) : ℝ := volume.real (ball (d+1) 1) * (d+1 : ℝ)

theorem factor_pos (d : ℕ) : 0 < factor d :=
  mul_pos (ENNReal.toReal_pos (ball_pos _).ne' (ball_compact _).measure_lt_top.ne) (by positivity)

theorem distance_cont : Continuous (fun p : ℝ × Coord d ↦ distance p.1 p.2) :=
  radius_cont.comp (stretch_cont.comp ((chord_cont.comp continuous_fst).prodMk
    ((Real.continuous_exp.comp continuous_fst).smul continuous_snd)))

theorem distance_nonneg (t : ℝ) (z : Coord d) : 0 ≤ distance t z := by
  rw [← chord_nonneg,distance,chord_radius]
  exact sqrt_nonneg _

theorem distance_diag {t : ℝ} (ht : 0 ≤ t) :
    distance t (0 : Coord d) = t := by
  simp only [distance,smul_zero,stretch,sqLen,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,Finset.sum_const_zero,add_zero,
    sqrt_sq (chord_nonneg.mpr ht),radius_chord]

theorem jacobian (hd : d = 1 ∨ d = 3) (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (speed t) * (density (d+1) (chord t) *
      multiplier (tilt d/(d+1)) (chord t)) =
      ENNReal.ofReal (2*(d+1 : ℝ)) * ENNReal.ofReal (sinh (2*t)^d) := by
  have hp := chord_nonneg.mpr ht
  rw [density,multiplier,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (speed_pos _).le,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [double_sinh]
  rcases hd with rfl | rfl
  · norm_num [tilt]
    ring
  · norm_num [tilt]
    linear_combination (-speed t*chord t^3) * speed_sq t

theorem formula (hd : d = 1 ∨ d = 3) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ t : ℝ, ∫⁻ z : Coord d, F (distance t z)) =
      ENNReal.ofReal (factor d) * ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (sinh (2*t)^d) * F t := by
  have h := reduced hd (F ∘ radius) (hF.comp radius_cont.measurable)
  have hm : Measurable (fun s ↦ multiplier (tilt d/(d+1)) s * (F ∘ radius) s) :=
    (multiplier_meas _).mul (hF.comp radius_cont.measurable)
  rw [radial _ _ hm,substitute_pos] at h
  apply (ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp
  refine h.trans ?_
  have hj (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      ENNReal.ofReal (speed t) * (density (d+1) (chord t) *
        (multiplier (tilt d/(d+1)) (chord t) * (F ∘ radius) (chord t))) =
      ENNReal.ofReal (2*(d+1 : ℝ)) * (ENNReal.ofReal (sinh (2*t)^d) * F t) := by
    rw [Function.comp_apply,radius_chord,← mul_assoc (density _ _),← mul_assoc,
      jacobian hd _ ht,mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ici hj,
    lintegral_const_mul _ (show Measurable (fun t ↦ ENNReal.ofReal (sinh (2*t)^d) * F t) by
      exact (show Measurable (fun t ↦ ENNReal.ofReal (sinh (2*t)^d)) by
        simp only [sinh_eq]; fun_prop).mul hF)]
  rw [factor,ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal
    (ball_compact _).measure_lt_top.ne,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  ring

end BMSZ.Analysis.Principal.Model.Polar
