import CombUnipotent.Analysis.SpFourHCGram

/-! # The compact flag weight on the wall of Sp(2,2) -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour
open Witt Real WallHC MeasureTheory
open QMat (pack)
open QFour (cross pack_size flag_pos)

def weight (g : G) : ℝ := (firstSq g ^ 2 * (√(areaSq g))^3)⁻¹

def shape (x : Space) := √(size (cross x))
def kernel (t : ℝ) (x : Space) : ℝ :=
  ((‖x.1.1‖^2 + shift t)^2 * (shape x + shift t)^3)⁻¹

theorem kernel_pos (t : ℝ) (x : Space) : 0 < kernel t x := by
  have := shift_pos t
  unfold kernel shape
  positivity

theorem kernel_cont (t : ℝ) : Continuous (kernel t) := by
  have h : Continuous shape := by unfold shape size cross mul adj; fun_prop
  have hc : Continuous fun x : Space ↦ (‖x.1.1‖^2 + shift t)^2 * (shape x + shift t)^3 := by
    fun_prop
  unfold kernel
  apply hc.inv₀
  intro x
  have := shift_pos t
  unfold shape
  positivity

theorem wall_upper {t : ℝ} (ht : 0 ≤ t) (k : K) :
    weight (wall t * k.val) ≤ 256 * exp (-7*t) * kernel t (compactRow k) := by
  obtain ⟨F,h₁,h₂,h₃,h₄⟩ := wall_gram t k
  have hv := (flag_pos F ht).2
  have hp := F.length_lower ht
  rw [← F.direction,h₃,pack_size] at hp
  have hs : exp (2*t) * shift t = exp (-2*t) := by rw [shift,← exp_add]; congr 1; ring
  have hl : exp (2*t) * (‖(compactRow k).1.1‖^2 + shift t) ≤ 2*F.lengthSq t := by
    rw [mul_add,hs]
    linarith [hp.1,hp.2]
  have h₅ : exp t * (shape (compactRow k) + shift t) ≤ 4*√(F.volumeSq t) := by
    refine le_trans ?_ (F.shifted_volume ht (sqrt_pos_of_pos hv) (sq_sqrt hv.le))
    rw [h₄,shape]
    exact mul_le_mul_of_nonneg_left (by linarith [sqrt_nonneg (size (cross (compactRow k)))])
      (exp_pos _).le
  have hp' := shift_pos t
  have hp₀ : 0 ≤ shape (compactRow k) := sqrt_nonneg _
  have he := (flag_pos F ht).1
  have hu := mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2) (pow_le_pow_left₀ (by unfold shape; positivity) h₅ 3)
    (by positivity) (by positivity)
  have hq : exp (-7*t) * (exp (2*t)^2 * exp t^3) = 1 := by
    rw [pow_two,pow_succ,pow_two,← exp_add,← exp_add,← exp_add,← exp_add,← exp_add]
    ring_nf
    rw [exp_zero]
  rw [weight,h₁,h₂,kernel,← div_eq_mul_inv,inv_eq_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hmul := mul_le_mul_of_nonneg_left hu (exp_pos (-7*t)).le
  rw [mul_pow (exp (2*t)),mul_pow (exp t)] at hmul
  linear_combination hmul -
    ((‖(compactRow k).1.1‖^2 + shift t)^2 * (shape (compactRow k) + shift t)^3) * hq

end BMSZ.Analysis.Principal.Model.SpFour
