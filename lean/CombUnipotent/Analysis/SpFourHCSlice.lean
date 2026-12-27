import CombUnipotent.Analysis.SpFourHCAverage

/-! # One thin real coordinate and three radial coordinates -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour.Tube
open Real MeasureTheory Set Polar WallHC
open QMat (H pack)
open QFour.Tube (split split_vol cube cube_meas cube_volume half half_meas half_bound norm_eq)
open scoped ENNReal

def slab (ε : ℝ) : Set H := {v | dev (pack v) ≤ ε}

theorem slab_meas (ε : ℝ) : MeasurableSet (slab ε) :=
  (isClosed_le (dev_cont.comp pack.continuous) continuous_const).measurableSet

theorem slab_iff (v : H) (ε : ℝ) : v ∈ slab ε ↔ (split v).1 ∈ Icc (-ε) ε :=
  (show |v 0| ≤ ε ↔ -ε ≤ v 0 ∧ v 0 ≤ ε from abs_le)

def slice (ε : ℝ) (f : Coord 3 → ℝ≥0∞) : H → ℝ≥0∞ :=
  (slab ε).indicator (fun v ↦ f (split v).2)

theorem slice_meas (ε : ℝ) {f : Coord 3 → ℝ≥0∞} (hf : Measurable f) : Measurable (slice ε f) :=
  (hf.comp (measurable_snd.comp split_vol.measurable)).indicator (slab_meas ε)

theorem slice_integral (ε : ℝ) (f : Coord 3 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v : H, slice ε f v) = (∫⁻ w, f w) * ENNReal.ofReal (2*ε) := by
  let F (p : ℝ × Coord 3) := (Icc (-ε) ε).indicator (fun _ ↦ (1:ℝ≥0∞)) p.1 * f p.2
  have hm : Measurable F :=
    ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
      (hf.comp measurable_snd)
  have he (v : H) : slice ε f v = F (split v) := by
    unfold F
    by_cases h : v ∈ slab ε
    · rw [slice,indicator_of_mem h,indicator_of_mem ((slab_iff _ _).mp h),one_mul]
    · rw [slice,indicator_of_notMem h,indicator_of_notMem (mt (slab_iff _ _).mpr h),zero_mul]
  rw [lintegral_congr he,split_vol.lintegral_comp hm]
  rw [show (volume : Measure (ℝ × Coord 3)) = volume.prod volume from rfl,lintegral_prod _ hm.aemeasurable]
  simp only [F,lintegral_const_mul _ hf]
  rw [lintegral_mul_const _ (measurable_const.indicator measurableSet_Icc),
    lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,one_mul,
    sub_neg_eq_add,two_mul,mul_comm]

def small : Coord 3 → ℝ≥0∞ := (cube (1/16)).indicator (fun _ ↦ 1)

theorem small_meas : Measurable small := measurable_const.indicator (cube_meas _)

theorem small_integral :
    (∫⁻ s, small s) = (ENNReal.ofReal (1/8))^3 := by
  rw [small,lintegral_indicator (cube_meas _),setLIntegral_const,one_mul,cube_volume]
  norm_num

def transverse (t : ℝ) := (Icc (0:ℝ) 1).indicator
  (fun r ↦ ENNReal.ofReal ((r + shift t)^3)⁻¹)

def clip (t : ℝ) (v : Coord 3) := transverse t (len v)

theorem transverse_meas (t : ℝ) : Measurable (transverse t) := by
  apply Measurable.indicator _ measurableSet_Icc
  fun_prop

theorem clip_meas (t : ℝ) : Measurable (clip t) := (transverse_meas _).comp len_cont.measurable

theorem density_bound (t r : ℝ) :
    Polar.density 3 r * transverse t r ≤ ENNReal.ofReal 3 * half t r := by
  by_cases h : r ∈ Icc (0:ℝ) 1
  · rw [transverse,indicator_of_mem h,half,indicator_of_mem h,Polar.density]
    simp only [Nat.cast_ofNat,show 3-1=(2:ℕ) from rfl]
    have hr := h.1
    have hs := shift_pos t
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    unfold WallHC.kernel
    field_simp
    nlinarith
  · simp only [transverse,half,indicator_of_notMem h,mul_zero,le_refl]

def constant : ℝ := (volume (ball 3 1)).toReal * 12

theorem constant_pos : 0 < constant := by
  exact mul_pos (ENNReal.toReal_pos (ball_pos 3).ne' (ball_compact 3).measure_lt_top.ne)
    (by norm_num)

theorem clip_bound {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ v, clip t v) ≤ ENNReal.ofReal (constant * (1+t)) := by
  unfold clip
  rw [Polar.radial 3 _ (transverse_meas t)]
  have hu : (∫⁻ r in Ici 0, Polar.density 3 r * transverse t r) ≤
      ENNReal.ofReal 3 * ENNReal.ofReal (4*(1+t)) := by
    refine (lintegral_mono (μ := volume.restrict (Ici 0)) (density_bound t)).trans ?_
    rw [lintegral_const_mul _ (half_meas _)]
    exact mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans (half_bound ht)) _
  refine (mul_le_mul_right hu _).trans_eq ?_
  rw [constant,mul_assoc,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ball_compact 3).measure_lt_top.ne,← ENNReal.ofReal_mul (by norm_num)]
  congr 2
  ring

theorem transverse_le (v : H) : len (split v).2 ≤ ‖v‖ := by
  rw [norm_eq,len,len]
  apply sqrt_le_sqrt
  simp only [sqLen,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change v 1 ^ 2 + (v 2 ^ 2 + v 3 ^ 2) ≤ v 0 ^ 2 + (v 1 ^ 2 + (v 2 ^ 2 + v 3 ^ 2))
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem clip_lower (t : ℝ) {v : H} (hv : ‖v‖ ≤ 1) :
    ENNReal.ofReal ((‖v‖ + shift t)^3)⁻¹ ≤ clip t (split v).2 := by
  have h : 0 ≤ len (split v).2 := sqrt_nonneg _
  have hu := transverse_le v
  rw [clip,transverse,indicator_of_mem (show len (split v).2 ∈ Icc (0:ℝ) 1 from ⟨h,hu.trans hv⟩)]
  apply ENNReal.ofReal_le_ofReal
  have hp := shift_pos t
  rw [inv_eq_one_div,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
    (add_le_add_left hu _) 3)

end BMSZ.Analysis.Principal.Model.SpFour.Tube
