import CombUnipotent.Analysis.PrincipalWittBall

/-!
# Euclidean radial measure and its Jacobian
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Polar
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal

def density (d : ℕ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((d:ℝ)*x^(d-1))

theorem density_meas (d : ℕ) : Measurable (density d) := by unfold density; fun_prop

theorem primitive (d : ℕ) [NeZero d] (r : ℝ) (hr : 0 ≤ r) :
    (∫⁻ x in Icc (0:ℝ) r, density d x) = ENNReal.ofReal (r^d) := by
  have hm : StrictMonoOn (fun x : ℝ ↦ x^d) (Icc 0 r) :=
    fun _ hx _ _ h ↦ pow_lt_pow_left₀ h hx.1 (NeZero.ne _)
  have he := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Icc (a := 0) (b := r))
    (fun x _ ↦ (hasDerivAt_pow d x).hasDerivWithinAt) hm.injOn (fun _ ↦ 1)
  rw [ContinuousOn.image_Icc_of_monotoneOn hr (by fun_prop) hm.monotoneOn,
    zero_pow (NeZero.ne d), setLIntegral_const,Real.volume_Icc,sub_zero,one_mul] at he
  rw [he]
  refine setLIntegral_congr_fun measurableSet_Icc (fun x hx ↦ ?_)
  have hx' : 0 ≤ x := hx.1
  rw [density,abs_of_nonneg (by positivity),mul_one]

def ray (d : ℕ) : Measure ℝ :=
  volume (ball d 1) • (volume.restrict (Ici 0)).withDensity (density d)

theorem cdf (d : ℕ) [NeZero d] (r : ℝ) :
    (volume.map (len (d := d))) (Iic r) = ray d (Iic r) := by
  rw [Measure.map_apply len_cont.measurable measurableSet_Iic,ray,smul_apply,
    smul_eq_mul,withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ici_inter_Iic]
  by_cases hr : 0 ≤ r
  · rw [primitive d r hr,mul_comm]
    exact ball_volume d r hr
  · have h : len (d := d) ⁻¹' Iic r = ∅ :=
      eq_empty_of_forall_notMem fun _ hx ↦ hr ((sqrt_nonneg _).trans hx)
    rw [h,measure_empty,Icc_eq_empty_of_lt (lt_of_not_ge hr),setLIntegral_empty,mul_zero]

theorem ray_map (d : ℕ) [NeZero d] : volume.map (len (d := d)) = ray d := by
  apply ext_cdf _ _ _ (cdf d)
  intro r
  rw [Measure.map_apply len_cont.measurable measurableSet_Iic]
  by_cases hr : 0 ≤ r
  · change volume (ball d r) ≠ ∞
    rw [ball_volume d r hr]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ball_compact d).measure_lt_top.ne
  · have h : len (d := d) ⁻¹' Iic r = ∅ :=
      eq_empty_of_forall_notMem fun _ hx ↦ hr ((sqrt_nonneg _).trans hx)
    simp [h]

theorem radial (d : ℕ) [NeZero d] (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Coord d, f (len x)) =
      volume (ball d 1) * ∫⁻ r in Ici (0:ℝ), density d r * f r := by
  rw [← lintegral_map hf len_cont.measurable,ray_map,ray,lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (density_meas d) hf]
  rfl

end BMSZ.Analysis.Principal.Model.Polar
