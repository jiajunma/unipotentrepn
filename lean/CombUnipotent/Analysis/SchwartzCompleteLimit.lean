import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Uniform limits of Schwartz Cauchy sequences -/

noncomputable section
namespace BMSZ.Analysis.SchwartzComplete
open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℕ → SchwartzMap E F} {g : E → F}

theorem tail_bound (h : CauchySeq f) (k n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, SchwartzMap.seminorm ℝ k n (f i - f j) < ε := by
  let p := SchwartzMap.seminorm ℝ k n (E := E) (F := F)
  have hp : Continuous p := (schwartz_withSeminorms ℝ E F).continuous_seminorm (k,n)
  have hn : {u | p u < ε} ∈ 𝓝 0 := (isOpen_lt hp continuous_const).mem_nhds
    (by simpa using hε)
  have hm : {z : SchwartzMap E F × SchwartzMap E F | p (z.2-z.1) < ε} ∈
      uniformity (SchwartzMap E F) := by
    rw [uniformity_eq_comap_nhds_zero]
    exact preimage_mem_comap hn
  obtain ⟨N,hN⟩ := cauchySeq_iff.mp h _ hm
  exact ⟨N,fun i hi j hj ↦ hN j hj i hi⟩

theorem weighted_zero (h : CauchySeq f)
    (hg : ∀ x, Tendsto (fun j ↦ f j x) atTop (𝓝 (g x)))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x, ‖x‖ ^ k * ‖f i x - g x‖ ≤ ε := by
  obtain ⟨N,hN⟩ := tail_bound h k 0 hε
  refine eventually_atTop.mpr ⟨N,fun i hi x ↦ ?_⟩
  apply le_of_tendsto ((tendsto_const_nhds.sub (hg x)).norm.const_mul _)
  refine eventually_atTop.mpr ⟨N,fun j hj ↦ ?_⟩
  exact (SchwartzMap.norm_pow_mul_le_seminorm ℝ (f i - f j) k x).trans (hN i hi j hj).le

variable [CompleteSpace F]

theorem uniform (h : CauchySeq f) :
    ∃ g : E → F, TendstoUniformly (fun j x ↦ f j x) g atTop := by
  have hpt (x : E) : CauchySeq (fun i ↦ f i x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := tail_bound h 0 0 hε
    refine ⟨N,fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (SchwartzMap.norm_le_seminorm ℝ (f i - f j) x) (hN i hi j hj)
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hpt x)
  refine ⟨g,Metric.tendstoUniformly_iff.mpr (fun ε hε ↦ ?_)⟩
  filter_upwards [weighted_zero h hg 0 (half_pos hε)] with j hj x
  rw [dist_comm,dist_eq_norm]
  simpa only [pow_zero,one_mul] using lt_of_le_of_lt (hj x) (half_lt_self hε)

abbrev derivative (f : ℕ → SchwartzMap E F) : ℕ → SchwartzMap E (E →L[ℝ] F) :=
  SchwartzMap.fderivCLM ℝ E F ∘ f

omit [CompleteSpace F] in
theorem cauchy_derivative (h : CauchySeq f) : CauchySeq (derivative f) :=
  (SchwartzMap.fderivCLM ℝ E F).uniformContinuous.comp_cauchySeq h

theorem derivative_limit (h : CauchySeq f)
    (hg : TendstoUniformly (fun j x ↦ f j x) g atTop) :
    Differentiable ℝ g ∧
      TendstoUniformly (fun j x ↦ derivative f j x) (fderiv ℝ g) atTop := by
  obtain ⟨g',hg'⟩ := uniform (cauchy_derivative h)
  have hd (x : E) : HasFDerivAt g (g' x) x :=
    hasFDerivAt_of_tendstoUniformly hg' (fun j y ↦ ((f j).differentiable y).hasFDerivAt)
      hg.tendsto_at x
  exact ⟨fun x ↦ (hd x).differentiableAt,(funext fun x ↦ (hd x).fderiv).symm ▸ hg'⟩

end BMSZ.Analysis.SchwartzComplete
