import CombUnipotent.Howe.CentralPolynomial
import CombUnipotent.Analysis.PositiveCompletion

/-!
# A uniform bound for a symmetric algebraic operator

Cauchy–Schwarz gives logarithmic convexity of the norms of successive
powers. Growth faster than the sum of the absolute coefficients would
contradict the monic relation. This works in an incomplete space and
also when the monic relation has degree zero.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
open Polynomial Finset

theorem convex_recurrence (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, a (i+1)^2 ≤ a i * a (i+2)) (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i)
    (n : ℕ) (hr : a n ≤ ∑ i ∈ range n, c i * a i) :
    a 1 ≤ (1 + ∑ i ∈ range n, c i) * a 0 := by
  let C := 1 + ∑ i ∈ range n, c i
  have hC : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg fun i _ ↦ hc i)
  by_contra! hn
  have hp (i : ℕ) : C * a i < a (i+1) := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      have ha' : 0 < a (i+1) := (mul_nonneg (by linarith : 0 ≤ C) (ha i)).trans_lt ih
      by_contra! hl
      have ht := (h i).trans (mul_le_mul_of_nonneg_left hl (ha i))
      have hd := mul_lt_mul_of_pos_right ih ha'
      nlinarith only [ht,hd]
  have hm : Monotone a := monotone_nat_of_le_succ fun i ↦
    (le_mul_of_one_le_left (ha i) hC).trans (hp i).le
  cases n with
  | zero =>
    simp only [range_zero,sum_empty] at hr
    have hv : a 0 = 0 := le_antisymm hr (ha 0)
    have h₀ := h 0
    rw [hv,zero_mul] at h₀
    rw [hv,mul_zero] at hn
    norm_num at h₀
    nlinarith
  | succ k =>
    refine (hp k).not_ge (hr.trans ?_)
    have hl : (∑ i ∈ range (k+1), c i * a i) ≤
        (∑ i ∈ range (k+1), c i) * a k := by
      rw [sum_mul]
      exact sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (hm (Nat.le_of_lt_succ (mem_range.mp hi))) (hc i)
    exact hl.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le) (ha k))

variable {E P : Type} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup P]
  [InnerProductSpace ℂ P] (j : E →ₗ[ℂ] P) (T : Module.End ℂ E)

theorem monic_norm (p : ℂ[X]) (hp : p.Monic) (h : aeval T p = 0) (x : E) :
    ‖j ((T ^ p.natDegree) x)‖ ≤
      ∑ i ∈ range p.natDegree, ‖p.coeff i‖ * ‖j ((T ^ i) x)‖ := by
  rw [aeval_eq_sum_range,sum_range_succ,hp.coeff_natDegree,one_smul] at h
  have he := DFunLike.congr_fun (eq_neg_of_add_eq_zero_left h) x
  change (∑ i ∈ range p.natDegree, p.coeff i • T ^ i) x = (-(T^p.natDegree)) x at he
  have hr := norm_sum_le (range p.natDegree) (fun i ↦ p.coeff i • j ((T^i) x))
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.neg_apply] at he
  have ha := congrArg j he
  simp only [map_sum,map_smul,map_neg] at ha
  rw [ha,norm_neg] at hr
  simpa only [norm_smul] using hr

theorem symmetric_bound (hs : ∀ x y, ⟪j (T x),j y⟫_ℂ = ⟪j x,j (T y)⟫_ℂ)
    (h : ∃ p : ℂ[X], p.Monic ∧ aeval T p = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖j (T x)‖ ≤ C * ‖j x‖ := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨1 + ∑ i ∈ range p.natDegree, ‖p.coeff i‖,by positivity,fun x ↦ ?_⟩
  have hc (i : ℕ) :
      ‖j ((T ^ (i+1)) x)‖ ^ 2 ≤ ‖j ((T ^ i) x)‖ * ‖j ((T ^ (i+2)) x)‖ := by
    have h₀ := norm_inner_le_norm (𝕜 := ℂ) (j ((T^i) x)) (j ((T^(i+2)) x))
    rw [show T^(i+2) = T * T^(i+1) from pow_succ' T (i+1),
      mul_apply_eq_comp,← hs,← mul_apply_eq_comp,← pow_succ'] at h₀
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at h₀
    rw [pow_succ' T (i+1),mul_apply_eq_comp]
    exact h₀
  have hu := convex_recurrence (fun i ↦ ‖j ((T ^ i) x)‖) (fun _ ↦ norm_nonneg _) hc
    (fun i ↦ ‖p.coeff i‖) (fun _ ↦ norm_nonneg _) _ (monic_norm j T p hp he x)
  simpa only [pow_one,pow_zero,one_apply_eq_self] using hu

end BMSZ.Howe.Sobolev
