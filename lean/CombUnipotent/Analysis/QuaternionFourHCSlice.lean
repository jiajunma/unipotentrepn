import CombUnipotent.Analysis.QuaternionFourHCJacobian
import CombUnipotent.Analysis.WallHCIntegral

/-! # Three thin directions and the first logarithmic integral -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour.Tube
open Real Set MeasureTheory
open QMat (H pack)
open scoped ENNReal

def cube (ε : ℝ) := univ.pi (fun _ : Fin 3 ↦ Icc (-ε) ε)

theorem cube_meas (ε : ℝ) : MeasurableSet (cube ε) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Icc)

theorem cube_volume (ε : ℝ) :
    volume (cube ε) = (ENNReal.ofReal (2*ε))^3 := by
  rw [cube,volume_pi_pi]
  simp [Real.volume_Icc,two_mul,sub_neg_eq_add]

def slab (ε : ℝ) : Set H := {v | dev (pack v) ≤ ε}

theorem slab_meas (ε : ℝ) : MeasurableSet (slab ε) :=
  (isClosed_le (dev_cont.comp pack.continuous) continuous_const).measurableSet

def split : H → ℝ × Coord 3 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (3+1) ↦ ℝ) 0) ∘ WithLp.ofLp

theorem split_vol : MeasurePreserving split :=
  (volume_preserving_piFinSuccAbove _ _).comp (PiLp.volume_preserving_ofLp _)

theorem slab_iff (v : H) (ε : ℝ) : v ∈ slab ε ↔ (split v).2 ∈ cube ε := by
  change dev (pack v) ≤ ε ↔ _
  rw [shift_dev,max_le_iff,max_le_iff]
  constructor
  · intro h i _
    apply abs_le.mp
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro h
    exact ⟨abs_le.mpr (h 0 (mem_univ _)),abs_le.mpr (h 1 (mem_univ _)),
      abs_le.mpr (h 2 (mem_univ _))⟩

def slice (ε : ℝ) (f : ℝ → ℝ≥0∞) : H → ℝ≥0∞ :=
  (slab ε).indicator (fun v ↦ f (v 0))

theorem slice_meas (ε : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable (slice ε f) :=
  (hf.comp (by fun_prop : Measurable (fun x : H ↦ x 0))).indicator (slab_meas ε)

theorem slice_integral (ε : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v : H, slice ε f v) = (∫⁻ s, f s) * (ENNReal.ofReal (2*ε))^3 := by
  let F (p : ℝ × Coord 3) := f p.1 * (cube ε).indicator (fun _ ↦ (1:ℝ≥0∞)) p.2
  have hm : Measurable F :=
    (hf.comp measurable_fst).mul ((measurable_const.indicator (cube_meas ε)).comp measurable_snd)
  have he (v : H) : slice ε f v = F (split v) := by
    unfold F
    by_cases h : v ∈ slab ε
    · rw [slice,indicator_of_mem h,indicator_of_mem ((slab_iff _ _).mp h),mul_one]; rfl
    · rw [slice,indicator_of_notMem h,indicator_of_notMem (mt (slab_iff _ _).mpr h),mul_zero]
  simp_rw [he]
  rw [split_vol.lintegral_comp hm]
  change (∫⁻ x, F x ∂volume.prod volume) = _
  rw [lintegral_prod F hm.aemeasurable]
  have hg : Measurable ((cube ε).indicator (fun _ ↦ (1:ℝ≥0∞))) :=
    measurable_const.indicator (cube_meas ε)
  simp only [F,lintegral_const_mul _ hg,lintegral_indicator (cube_meas ε),setLIntegral_const,
    one_mul,cube_volume,lintegral_mul_const _ hf]

def small : ℝ → ℝ≥0∞ := (Icc (-(1/16:ℝ)) (1/16)).indicator (fun _ ↦ 1)
theorem small_meas : Measurable small := measurable_const.indicator measurableSet_Icc

theorem small_integral :
    (∫⁻ s, small s) = ENNReal.ofReal (1/8) := by
  rw [small,lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,one_mul]
  norm_num

def half (t : ℝ) : ℝ → ℝ≥0∞ := (Icc 0 1).indicator
  (fun r ↦ ENNReal.ofReal (WallHC.kernel t r))

theorem half_meas (t : ℝ) : Measurable (half t) := by
  apply Measurable.indicator _ measurableSet_Icc
  unfold WallHC.kernel
  fun_prop

theorem half_bound {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ s, half t s) ≤ ENNReal.ofReal (4*(1+t)) := by
  have hc := (WallHC.kernel_cont t (u := 1)).integrableOn_compact
    (μ := volume) isCompact_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc (0:ℝ) 1)] WallHC.kernel t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact inv_nonneg.mpr (add_nonneg hx.1 (WallHC.shift_pos _).le)
  rw [half,lintegral_indicator measurableSet_Icc,← ofReal_integral_eq_lintegral_ofReal hc hn]
  exact ENNReal.ofReal_le_ofReal (WallHC.kernel_integral zero_le_one (by norm_num) ht)

def both (t s : ℝ) := half t s + half t (-s)

theorem both_meas (t : ℝ) : Measurable (both t) :=
  (half_meas t).add ((half_meas t).comp measurable_neg)

theorem both_bound {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ s, both t s) ≤ ENNReal.ofReal (8*(1+t)) := by
  unfold both
  rw [lintegral_add_left (half_meas _),lintegral_neg_eq_self]
  refine (add_le_add (half_bound ht) (half_bound ht)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem both_lower {t s : ℝ} (hs : |s| ≤ 1) :
    ENNReal.ofReal (WallHC.kernel t |s|) ≤ both t s := by
  have h : |s| ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _,hs⟩
  have he : half t |s| = ENNReal.ofReal (WallHC.kernel t |s|) :=
    indicator_of_mem h _
  rw [← he,both]
  rcases le_total 0 s with h₁|h₁
  · rw [abs_of_nonneg h₁]; exact le_add_right le_rfl
  · rw [abs_of_nonpos h₁]; exact le_add_left le_rfl

end BMSZ.Analysis.Principal.Model.QFour.Tube
