import CombUnipotent.Theory.GoodIntegralSourceLipschitz

/-! # Strong smoothness implies operator-norm smoothness -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Filter Topology Metric
open scoped Classical ContDiff

namespace Directional.Operator

variable {X A B : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {f : X → A →L[ℝ] B}

variable {g : X → A →L[ℝ] X →L[ℝ] B}

omit [FiniteDimensional ℝ X] [CompleteSpace A] in
theorem smooth_derivative (h : ∀ a, ContDiff ℝ ∞ (fun x ↦ f x a))
    (hg : ∀ x a, g x a = fderiv ℝ (fun y ↦ f y a) x) (a : A) :
    ContDiff ℝ ∞ (fun x ↦ g x a) := by
  simp only [hg]
  exact (h a).fderiv_right (by simp)

/-- The mean value inequality for each test vector bounds the remainder
in operator norm by the oscillation of the derivative on a small ball. -/
theorem has_derivative (h : ∀ a, ContDiff ℝ ∞ (fun x ↦ f x a))
    (hg : ∀ x a, g x a = fderiv ℝ (fun y ↦ f y a) x) (x : X) :
    HasFDerivAt f (g x).flip x := by
  have hc := continuous (smooth_derivative h hg)
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) ε hε
  filter_upwards [ball_mem_nhds x hr] with y hy
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  let F (z : X) := f z a - g x a z
  have hD (z : X) : HasFDerivAt F (g z a - g x a) z := by
    rw [hg z a]
    exact ((h a).differentiable (by simp) z).hasFDerivAt.sub (g x a).hasFDerivAt
  have hb (z : X) (hz : z ∈ ball x r) : ‖fderiv ℝ F z‖ ≤ ε * ‖a‖ := by
    rw [(hD z).fderiv]
    have he : ‖g z - g x‖ ≤ ε := by
      have h' := hr' (mem_ball.mp hz)
      rw [dist_eq_norm] at h'
      exact h'.le
    exact ((g z - g x).le_opNorm a).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have hs := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hD z).differentiableAt) hb (mem_ball_self hr) hy
  change ‖f y a - f x a - g x a (y - x)‖ ≤ ε * ‖y - x‖ * ‖a‖
  unfold F at hs
  rw [map_sub,sub_sub_sub_comm,mul_right_comm]
  exact hs

private theorem finite_order (h : ∀ a, ContDiff ℝ ∞ (fun x ↦ f x a)) (n : ℕ) :
    ContDiff ℝ n f := by
  induction n generalizing B with
  | zero => exact contDiff_zero.mpr (continuous h)
  | succ n ih =>
    choose g hg using derivative h
    have hd := has_derivative h hg
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hd x).differentiableAt,by simp,?_⟩
    have he : fderiv ℝ f = fun x ↦ (g x).flip := funext fun x ↦ (hd x).fderiv
    rw [he]
    let T : (A →L[ℝ] X →L[ℝ] B) →L[ℝ] X →L[ℝ] A →L[ℝ] B :=
      (ContinuousLinearMap.flipₗᵢ ℝ A X B).toContinuousLinearEquiv.toContinuousLinearMap
    have ht : ContDiff ℝ (n : ℕ∞ω) T := by
      apply ContinuousLinearMap.contDiff
    exact ht.comp (ih (smooth_derivative h hg))

/-- No regularity of the operator-valued function is required in the
hypotheses except for smoothness after evaluation at each test vector. -/
theorem smooth (h : ∀ a, ContDiff ℝ ∞ (fun x ↦ f x a)) : ContDiff ℝ ∞ f :=
  contDiff_infty.mpr (finite_order h)

end Directional.Operator

end BMSZ.Theory.GoodIntegral
