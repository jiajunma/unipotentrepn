import CombUnipotent.Analysis.QuaternionFourHCUpper

/-! # A uniform lower bound for the volume of the thin tube -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour.Tube
open Real Set MeasureTheory
open QMat (H pack)
open scoped ENNReal

def band : Set H := {x | 1/2 < ‖x‖ ∧ ‖x‖ < 2/3}
def disc : Set H := {x | ‖x‖ < 1/8}

theorem band_open : IsOpen band :=
  by
    change IsOpen ({x : H | 1/2 < ‖x‖} ∩ {x : H | ‖x‖ < 2/3})
    exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem disc_open : IsOpen disc := isOpen_lt continuous_norm continuous_const

theorem band_pos : 0 < volume band := by
  apply band_open.measure_pos volume
  have he : ‖pack.symm e‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← pack_size,pack.apply_symm_apply,size_e,one_pow]
  refine ⟨(3/5:ℝ) • pack.symm e,?_⟩
  simp [band,norm_smul,he]
  norm_num

theorem disc_pos : 0 < volume disc :=
  disc_open.measure_pos volume ⟨0,by norm_num [disc]⟩

theorem radius {ε : ℝ} (hε : ε ≤ 1/16) {v : H} (hv : v ∈ slab ε)
    (h : v 0 ∈ Icc (-(1/16:ℝ)) (1/16)) : ‖v‖ ≤ 1/8 := by
  have hv' : max |v 1| (max |v 2| |v 3|) ≤ 1/16 := (shift_dev _).symm.trans_le
    ((show dev (pack v) ≤ ε from hv).trans hε)
  rw [max_le_iff,max_le_iff] at hv'
  have sq (u : ℝ) (hu : |u| ≤ 1/16) : u^2 ≤ (1/16:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [norm_eq,Polar.len,Polar.sqLen,Fin.sum_univ_succ]
  norm_num [Fin.sum_univ_succ,sqrt_le_iff]
  change v 0 ^ 2 + (v 1 ^ 2 + (v 2 ^ 2 + v 3 ^ 2)) ≤ 1 / 64
  nlinarith [sq _ (abs_le.mpr h),sq _ hv'.1,sq _ hv'.2.1,sq _ hv'.2.2]

theorem included {ε : ℝ} (hε : ε ≤ 1/16) {a b c d : H} (ha : a ∈ band)
    (hc : c ∈ disc) (hd : d ∈ disc)
    (hv : shiftRow a c d b ∈ slab ε)
    (h : shiftRow a c d b 0 ∈ Icc (-(1/16:ℝ)) (1/16)) :
    ((a,b),(c,d)) ∈ tube ε := by
  have ha₁ : 1/2 < ‖a‖ := ha.1
  have ha₂ : ‖a‖ < 2/3 := ha.2
  have hc' : ‖c‖ < 1/8 := hc
  have hd' : ‖d‖ < 1/8 := hd
  have hp : ‖c‖*‖d‖ ≤ (1/8:ℝ)*(1/8) :=
    mul_le_mul hc'.le hd'.le (norm_nonneg _) (by norm_num)
  have hh : ‖prod a b‖ ≤ ‖shiftRow a c d b‖ + ‖prod c d‖ := by
    simpa only [shiftRow,add_sub_cancel_right] using
      norm_sub_le (shiftRow a c d b) (prod c d)
  rw [prod_norm,prod_norm] at hh
  have hb : ‖b‖ ≤ 1/2 := by nlinarith [radius hε hv h]
  constructor
  · rw [energy]
    change (‖a‖^2+‖b‖^2)+(‖c‖^2+‖d‖^2) ≤ 1
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha₂.le 2,
      pow_le_pow_left₀ (norm_nonneg _) hb 2,pow_le_pow_left₀ (norm_nonneg _) hc'.le 2,
      pow_le_pow_left₀ (norm_nonneg _) hd'.le 2]
  · rwa [← shift_cross]

theorem fibre_volume {ε : ℝ} (hε : ε ≤ 1/16) {a c d : H} (ha : a ∈ band)
    (hc : c ∈ disc) (hd : d ∈ disc) :
    ENNReal.ofReal (1/8) * (ENNReal.ofReal (2*ε))^3 ≤
      ∫⁻ b, (tube ε).indicator (fun _ ↦ (1:ℝ≥0∞)) ((a,b),(c,d)) := by
  have hn : a ≠ 0 := norm_ne_zero_iff.mp
    (ne_of_gt ((show (0:ℝ) < 1/2 by norm_num).trans ha.1))
  have hu : ENNReal.ofReal 1 ≤ ENNReal.ofReal (‖a‖^4)⁻¹ :=
    ENNReal.ofReal_le_ofReal (one_le_inv₀ (by positivity) |>.mpr
      (pow_le_one₀ (norm_nonneg _) (ha.2.le.trans (by norm_num))))
  rw [ENNReal.ofReal_one] at hu
  rw [← small_integral,← slice_integral ε _ small_meas]
  apply le_trans (le_mul_of_one_le_left' hu)
  rw [← shift_integral hn c d _ (slice_meas ε small_meas)]
  refine lintegral_mono fun b ↦ ?_
  by_cases h : shiftRow a c d b ∈ slab ε
  · rw [slice,indicator_of_mem h,small]
    by_cases he : shiftRow a c d b 0 ∈ Icc (-(1/16:ℝ)) (1/16)
    · rw [indicator_of_mem he,indicator_of_mem (included hε ha hc hd h he)]
    · rw [indicator_of_notMem he]
      exact bot_le
  · rw [slice,indicator_of_notMem h]
    exact bot_le

def base := volume band * volume disc * volume disc * ENNReal.ofReal (1/8)

theorem base_pos : 0 < base :=
  by
    rw [base]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero band_pos.ne'
      disc_pos.ne') disc_pos.ne') (ENNReal.ofReal_pos.mpr (by norm_num)).ne')

theorem base_finite : base ≠ ∞ := by
  have hb := measure_mono (μ := (volume : Measure H))
    (show band ⊆ Metric.closedBall 0 1 from fun x hx ↦ by
      rw [Metric.mem_closedBall,dist_zero_right]; exact hx.2.le.trans (by norm_num))
  have hd := measure_mono (μ := (volume : Measure H))
    (show disc ⊆ Metric.closedBall 0 1 from fun x hx ↦ by
      rw [Metric.mem_closedBall,dist_zero_right]; exact (show ‖x‖ < 1/8 from hx).le.trans (by norm_num))
  have hc : volume (Metric.closedBall (0:H) 1) < ∞ := (isCompact_closedBall _ _).measure_lt_top
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (hb.trans_lt hc).ne
    (hd.trans_lt hc).ne) (hd.trans_lt hc).ne) ENNReal.ofReal_ne_top

theorem tube_volume_lower {ε : ℝ} (hε : ε ≤ 1/16) :
    base * (ENNReal.ofReal (2*ε))^3 ≤ volume (tube ε) := by
  let f := (tube ε).indicator (fun _ ↦ (1:ℝ≥0∞))
  have he : volume (tube ε) = ∫⁻ x, f x := by
    rw [show f = _ from rfl,lintegral_indicator (tube_compact ε).measurableSet,setLIntegral_const,
      one_mul]
  rw [he,iterate _ (measurable_const.indicator (tube_compact ε).measurableSet)]
  let b := ENNReal.ofReal (1/8) * (ENNReal.ofReal (2*ε))^3
  have hi : base * (ENNReal.ofReal (2*ε))^3 = ∫⁻ _ in band, ∫⁻ _ in disc, ∫⁻ _ in disc, b := by
    simp only [setLIntegral_const,b,base]
    ac_rfl
  rw [hi]
  refine le_trans ?_ (setLIntegral_le_lintegral band _)
  refine setLIntegral_mono' band_open.measurableSet fun a ha ↦ ?_
  refine le_trans ?_ (setLIntegral_le_lintegral disc _)
  refine setLIntegral_mono' disc_open.measurableSet fun c hc ↦ ?_
  refine le_trans ?_ (setLIntegral_le_lintegral disc _)
  exact setLIntegral_mono' disc_open.measurableSet fun d hd ↦ fibre_volume hε ha hc hd

end BMSZ.Analysis.Principal.Model.QFour.Tube
