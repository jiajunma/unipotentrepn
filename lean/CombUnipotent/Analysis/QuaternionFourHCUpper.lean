import CombUnipotent.Analysis.QuaternionFourHCFubini

/-! # Upper estimate for the integral over the invariant tube -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour.Tube
open Real Set MeasureTheory
open QMat (H pack)
open scoped ENNReal

def unit : H → ℝ≥0∞ := (Metric.closedBall (0:H) 1).indicator (fun _ ↦ 1)

theorem unit_meas : Measurable unit :=
  measurable_const.indicator measurableSet_closedBall

theorem unit_integral : (∫⁻ x, unit x) = volume (Metric.closedBall (0:H) 1) := by
  rw [unit,lintegral_indicator measurableSet_closedBall,setLIntegral_const,one_mul]

theorem test_point (t ε : ℝ) (a b c d : H) :
    test t ε ((a,b),(c,d)) ≤ ENNReal.ofReal ((‖c‖^2 + WallHC.shift t)^2)⁻¹ *
      slice ε (both t) (shiftRow a c d b) := by
  by_cases hx : ((a,b),(c,d)) ∈ cap ε
  · have hp := WallHC.shift_pos t
    have hs : shiftRow a c d b ∈ slab ε := by
      change dev (pack _) ≤ ε
      rw [shift_cross]
      exact hx.1.2
    have hm : |shiftRow a c d b 0| ≤ 1 := by
      rw [← shift_scalar]
      exact (show |scalar ((a,b),(c,d))| ≤ 1 from by
        have h := (cross_le _).trans hx.1.1
        unfold scalar
        linarith)
    rw [test,indicator_of_mem hx,slice,indicator_of_mem hs]
    apply le_trans _ (mul_le_mul_right (both_lower hm) _)
    rw [← ENNReal.ofReal_mul (by positivity),kernel,Prod.swap_prod_mk,scalar_flip,shift_scalar,
      WallHC.kernel,mul_inv]
  · rw [test,indicator_of_notMem hx]
    exact bot_le

theorem cap_coords {ε : ℝ} {a b c d : H} (hx : ((a,b),(c,d)) ∈ cap ε) :
    ‖a‖ ≤ 1 ∧ ‖c‖ ≤ 1 ∧ ‖d‖ ≤ 1 ∧ ‖c‖ ≤ ‖a‖ := by
  have h := hx.1.1
  rw [energy] at h
  change (‖a‖^2+‖b‖^2)+(‖c‖^2+‖d‖^2) ≤ 1 at h
  have hu := sq_nonneg ‖a‖
  have hv := sq_nonneg ‖b‖
  have hw := sq_nonneg ‖c‖
  have hz := sq_nonneg ‖d‖
  exact ⟨by nlinarith,by nlinarith,by nlinarith,hx.2⟩

theorem test_fibre (t ε : ℝ) {a c : H} (ha : a ≠ 0) (hc : c ≠ 0) (d : H) :
    (∫⁻ b : H, test t ε ((a,b),(c,d))) ≤
      radial t a * (radial t c * (unit d * ∫⁻ v : H, slice ε (both t) v)) := by
  by_cases h : ∃ b, ((a,b),(c,d)) ∈ cap ε
  · obtain ⟨b,hb⟩ := h
    obtain ⟨ha',hc',hd',he⟩ := cap_coords hb
    have hm := slice_meas ε (both_meas t)
    have hm' : Measurable (fun b ↦ slice ε (both t) (shiftRow a c d b)) := by
      apply hm.comp
      unfold shiftRow prod Witt.mul
      fun_prop
    refine (lintegral_mono (fun b ↦ test_point t ε a b c d)).trans ?_
    rw [lintegral_const_mul _ hm',shift_integral ha c d _ hm,unit,
      indicator_of_mem (by simpa [Metric.mem_closedBall] using hd' : d ∈ Metric.closedBall (0:H) 1),one_mul,← mul_assoc,← mul_assoc]
    apply mul_le_mul_left
    have hf := WallHC.shift_pos t
    have hi := shifted_pair (norm_pos_iff.mpr hc) (norm_pos_iff.mpr ha) t
    rw [max_eq_right he,mul_comm _ ((‖a‖^2*(‖a‖^2 + WallHC.shift t))⁻¹)] at hi
    rw [radial,radial,clipped,indicator_of_mem (show ‖a‖ ∈ Icc (0:ℝ) 1 from
      ⟨norm_nonneg _,ha'⟩),indicator_of_mem (show ‖c‖ ∈ Icc (0:ℝ) 1 from ⟨norm_nonneg _,hc'⟩),
      cutoff,cutoff,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hi
  · have hz (b : H) : test t ε ((a,b),(c,d)) = 0 :=
      indicator_of_notMem (fun he ↦ h ⟨b,he⟩) _
    simp only [hz,lintegral_zero]
    exact bot_le

theorem majorize (t ε : ℝ) :
    (∫⁻ x, test t ε x) ≤
      (∫⁻ a, radial t a)^2 * volume (Metric.closedBall (0:H) 1) *
      ((∫⁻ s, both t s) * (ENNReal.ofReal (2*ε))^3) := by
  rw [iterate _ (test_meas _ _)]
  have hm := radial_meas t
  let q := ∫⁻ v : H, slice ε (both t) v
  refine le_trans (b :=
    ∫⁻ a, ∫⁻ c, ∫⁻ d, radial t a * (radial t c * (unit d * q))) ?_ ?_
  · have hn : ∀ᵐ a : H, a ≠ 0 := by simp [ae_iff]
    refine lintegral_mono_ae ?_
    filter_upwards [hn] with a ha
    refine lintegral_mono_ae ?_
    filter_upwards [hn] with c hc
    exact lintegral_mono (test_fibre t ε ha hc)
  · have hu (a c : H) : (∫⁻ d, radial t a * (radial t c * (unit d * q))) =
        radial t a * (radial t c * (volume (Metric.closedBall (0:H) 1) * q)) := by
      have hf : Measurable (fun d ↦ unit d * q) := unit_meas.mul measurable_const
      have hg : Measurable (fun d ↦ radial t c * (unit d * q)) := measurable_const.mul hf
      rw [lintegral_const_mul _ hg,lintegral_const_mul _ hf,lintegral_mul_const _ unit_meas,
        unit_integral]
    simp_rw [hu]
    have hv (a : H) : (∫⁻ c, radial t a * (radial t c * (volume (Metric.closedBall (0:H) 1) * q))) =
        radial t a * ((∫⁻ c, radial t c) * (volume (Metric.closedBall (0:H) 1) * q)) := by
      have hf : Measurable (fun c ↦ radial t c * (volume (Metric.closedBall (0:H) 1) * q)) :=
        hm.mul measurable_const
      rw [lintegral_const_mul _ hf,lintegral_mul_const _ hm]
    simp_rw [hv]
    rw [lintegral_mul_const _ hm]
    rw [pow_two,← slice_integral ε _ (both_meas _)]
    simp only [q,mul_assoc,le_refl]

end BMSZ.Analysis.Principal.Model.QFour.Tube
