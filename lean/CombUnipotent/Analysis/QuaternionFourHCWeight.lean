import CombUnipotent.Analysis.QuaternionFourHCGram

/-! # The compact flag weight on the wall of O*(8) -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour
open Witt Real WallHC MeasureTheory
open QMat (pack)

def weight (g : G) : ℝ := (firstSq g ^ 2 * √(areaSq g))⁻¹

def scalar (x : Space) := (cross x).1.re
def kernel (t : ℝ) (x : Space) : ℝ :=
  ((‖x.1.1‖^2 + shift t)^2 * (|scalar x| + shift t))⁻¹

theorem kernel_pos (t : ℝ) (x : Space) : 0 < kernel t x := by
  have := shift_pos t
  unfold kernel
  positivity

theorem kernel_cont (t : ℝ) : Continuous (kernel t) := by
  have h : Continuous scalar := by unfold scalar cross mul adj; fun_prop
  have hc : Continuous fun x : Space ↦ (‖x.1.1‖^2 + shift t)^2 * (|scalar x| + shift t) := by
    fun_prop
  unfold kernel
  apply hc.inv₀
  intro x
  have := shift_pos t
  positivity

theorem flag_pos (F : Flag) {t : ℝ} (ht : 0 ≤ t) :
    0 < F.lengthSq t ∧ 0 < F.volumeSq t := by
  have hs : 0 ≤ sinh t := by
    rw [sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)
  rw [F.gram]
  have := F.s₀
  exact ⟨lt_of_lt_of_le (exp_pos _) (F.length_lower ht).1,by positivity⟩

theorem wall_positive {t : ℝ} (ht : 0 ≤ t) (k : K) :
    0 < firstSq (wall t * k.val) ∧ 0 < areaSq (wall t * k.val) := by
  obtain ⟨F,h₁,h₂,_⟩ := wall_gram t k
  rw [h₁,h₂]
  exact flag_pos _ ht

theorem wall_cont {t : ℝ} (ht : 0 ≤ t) : Continuous fun k : K ↦ weight (wall t * k.val) := by
  have hc (x : Space) : Continuous fun k : K ↦ act (wall t * k.val) x := by
    have h : Continuous fun k : K ↦ (wall t * k.val,x) :=
      (continuous_const.mul continuous_subtypeVal).prodMk continuous_const
    exact act_cont.comp h
  have hn : Continuous size := by unfold size; fun_prop
  have he : Continuous (fun p : Space × Space ↦ form p.1 p.2) := by
    unfold form pair mul adj
    fun_prop
  have h₁ : Continuous fun k : K ↦ firstSq (wall t * k.val) :=
    datum.energy_cont.comp (hc E)
  have h₂ : Continuous fun k : K ↦ secondSq (wall t * k.val) :=
    datum.energy_cont.comp (hc U)
  have h₄ := he.comp ((hc E).prodMk (hc U))
  have h₅ := hn.comp h₄
  have h₆ := (h₁.mul h₂).sub h₅
  have h₃ : Continuous fun k : K ↦ areaSq (wall t * k.val) := h₆
  have hh := (h₁.pow 2).mul h₃.sqrt
  unfold weight
  apply hh.inv₀
  intro k
  obtain ⟨ha,hb⟩ := wall_positive ht k
  exact (mul_pos (pow_pos ha 2) (sqrt_pos_of_pos hb)).ne'

theorem wall_upper {t : ℝ} (ht : 0 ≤ t) (k : K) :
    weight (wall t * k.val) ≤ 16 * exp (-5*t) * kernel t (compactRow k) := by
  obtain ⟨F,h₁,h₂,h₃,h₄⟩ := wall_gram t k
  have hv := (flag_pos F ht).2
  have hp := F.length_lower ht
  rw [← F.direction,h₃,pack_size] at hp
  have hs : exp (2*t) * shift t = exp (-2*t) := by rw [shift,← exp_add]; congr 1; ring
  have hl : exp (2*t) * (‖(compactRow k).1.1‖^2 + shift t) ≤ 2*F.lengthSq t := by
    rw [mul_add,hs]
    linarith [hp.1,hp.2]
  have h₅ : exp t * (|scalar (compactRow k)| + shift t) ≤ 4*√(F.volumeSq t) := by
    refine le_trans ?_ (F.shifted_volume ht (sqrt_pos_of_pos hv) (sq_sqrt hv.le))
    rw [h₄,scalar]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (cross (compactRow k)).1.re])
      (exp_pos _).le
  have hp' := shift_pos t
  have he := (flag_pos F ht).1
  have hu := mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2) h₅
    (by positivity) (by positivity)
  have hq : exp (-5*t) * (exp (2*t)^2 * exp t) = 1 := by
    rw [pow_two,← exp_add,← exp_add,← exp_add,show -5*t+(2*t+2*t+t) = 0 by ring,exp_zero]
  rw [weight,h₁,h₂,kernel,← div_eq_mul_inv,inv_eq_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hmul := mul_le_mul_of_nonneg_left hu (exp_pos (-5*t)).le
  rw [mul_pow (exp (2*t))] at hmul
  linear_combination hmul -
    ((‖(compactRow k).1.1‖^2 + shift t)^2 * (|scalar (compactRow k)| + shift t)) * hq

theorem wall_lower {t : ℝ} (ht : 0 ≤ t) (k : K) :
    exp (-5*t) / 2 ≤ weight (wall t * k.val) := by
  obtain ⟨F,h₁,h₂,_⟩ := wall_gram t k
  obtain ⟨hp,hv⟩ := flag_pos F ht
  have hs : 0 ≤ sinh t := by
    rw [sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)
  have hl : F.lengthSq t ≤ exp (2*t) := by
    have h : F.p₀ ≤ 1 := by linarith [F.column,F.mpos]
    have hu : exp (-2*t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hm : 1 ≤ exp (2*t) := one_le_exp_iff.mpr (by linarith)
    unfold Flag.lengthSq
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) F.mpos]
  have hr : √(F.volumeSq t) ≤ 2*exp t := by
    have ha : exp (-t) + sinh t * F.s ≤ exp t := by
      have hh := mul_le_mul_of_nonneg_left F.s₂ hs
      rw [sinh_eq] at hh ⊢
      linarith
    have hb : sinh t * F.r ≤ exp t := by
      have hh := mul_le_mul_of_nonneg_left F.r₁ hs
      rw [sinh_eq] at hh ⊢
      linarith [exp_pos (-t),exp_pos t]
    have hf := F.s₀
    have hg := F.r₀
    rw [F.gram,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have ha' := pow_le_pow_left₀ (by positivity) ha 2
    have hb' := pow_le_pow_left₀ (by positivity) hb 2
    nlinarith [sq_nonneg (exp t)]
  have h := mul_le_mul (pow_le_pow_left₀ hp.le hl 2) hr (sqrt_nonneg _) (by positivity)
  rw [weight,h₁,h₂,inv_eq_one_div,div_le_div_iff₀ (by norm_num) (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [show (exp (2*t))^2 * (2 * exp t) = 2 * exp (5*t) by
    rw [pow_two,← exp_add,mul_left_comm _ 2,← exp_add]; ring_nf]
  rw [mul_left_comm,← exp_add,show -5*t + 5*t = 0 by ring,exp_zero,mul_one,one_mul]

end BMSZ.Analysis.Principal.Model.QFour
