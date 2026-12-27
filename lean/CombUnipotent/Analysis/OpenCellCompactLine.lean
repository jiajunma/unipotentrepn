import CombUnipotent.Analysis.OpenCellCompactMetric

/-! # The one-dimensional estimate for compact differentiation -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
open Closure

theorem endpoint {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t) t) :
    f 0 ^ 2 ≤ ∫ t in (0:ℝ)..1, 2 * f t ^ 2 + g t ^ 2 := by
  let F (t : ℝ) := (t-1) * f t ^ 2
  let G (t : ℝ) := f t ^ 2 + (t-1) * (2 * f t * g t)
  have h (t) : HasDerivAt F (G t) t := by
    simpa [F,G,Pi.mul_def] using! ((hasDerivAt_id' t).sub_const 1).mul ((hd t).pow 2)
  have hc : Continuous G := by unfold G; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ h x)
    (hc.intervalIntegrable 0 1)
  simp only [F,sub_self,zero_mul,zero_sub,neg_mul,one_mul,neg_neg] at he
  rw [← he]
  apply intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
    ((show Continuous (fun t ↦ 2 * f t ^ 2 + g t ^ 2) by fun_prop).intervalIntegrable _ _)
  rintro t ⟨ht,ht'⟩
  unfold G
  nlinarith [sq_nonneg (f t + g t),sq_nonneg (f t - g t),
    mul_nonneg ht (add_nonneg (sq_nonneg (f t)) (sq_nonneg (g t))),
    mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg (f t + g t))]

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

theorem endpoint_vector {f g : ℝ → Q} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt (fun s ↦ ⟪f 0,f s⟫_ℂ) ⟪f 0,g t⟫_ℂ t) :
    ‖f 0‖ ^ 2 ≤ ∫ t in (0:ℝ)..1, 2 * ‖f t‖ ^ 2 + ‖g t‖ ^ 2 := by
  by_cases h : f 0 = 0
  · rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ by positivity
  let L (x : Q) := (⟪f 0,x⟫_ℂ).re
  have hc : Continuous L := by unfold L; fun_prop
  have hL (x) : L x ^ 2 ≤ ‖f 0‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow,← sq_abs (L x)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) _
  apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))).mp
  rw [← intervalIntegral.integral_const_mul]
  have he := endpoint (f := L ∘ f) (g := L ∘ g) (hc.comp hf) (hc.comp hg)
    (fun t ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t))
  have he' : (L ∘ f) 0 = ‖f 0‖ ^ 2 :=
    by simp [L,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
  rw [he',sq (‖f 0‖^2)] at he
  apply he.trans
  apply intervalIntegral.integral_mono_on zero_le_one
    ((show Continuous (fun t ↦ 2 * (L ∘ f) t ^ 2 + (L ∘ g) t ^ 2) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun t ↦ ‖f 0‖ ^ 2 * (2 * ‖f t‖ ^ 2 + ‖g t‖ ^ 2)) by
      fun_prop).intervalIntegrable _ _)
  intro t _
  simp only [Function.comp_apply]
  linarith [hL (f t),hL (g t)]

end Compact
end BMSZ.Analysis.OpenCell
