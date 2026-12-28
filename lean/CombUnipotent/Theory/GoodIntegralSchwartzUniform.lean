import CombUnipotent.Theory.GoodIntegralSchwartzDerivative

/-! # Lifting pointwise derivatives in the weighted uniform norm -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {G : Type} [TopologicalSpace G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Type} [TopologicalSpace K] [CompactSpace K]
  {v : E → G →ᵇ C(K,ℂ)} {L : E → E →L[ℝ] G →ᵇ C(K,ℂ)}

open Metric

/-- Pointwise tests are taken with the candidate norm derivative. -/
def Tests (v : E → G →ᵇ C(K,ℂ)) (L : E → E →L[ℝ] G →ᵇ C(K,ℂ)) : Prop :=
  ∀ g k x, HasFDerivAt (fun y ↦ v y g k) ((point g k).comp (L x)) x

theorem Tests.estimate (h : Tests v L) {x : E} {r C : ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) (hb : ∀ y ∈ ball x r, ‖L y‖ ≤ C) {y : E} (hy : y ∈ ball x r) :
    ‖v y - v x‖ ≤ C * ‖y - x‖ := by
  have hp := mul_nonneg hC (norm_nonneg (y - x))
  refine (BoundedContinuousFunction.norm_le hp).mpr fun g ↦
    (ContinuousMap.norm_le _ hp).mpr fun k ↦ ?_
  apply (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (h g k z).hasFDerivWithinAt) _ (mem_ball_self hr) hy
  intro z hz
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun a ↦ ?_
  exact (((L z a g).norm_coe_le_norm k).trans ((L z a).norm_coe_le_norm g)).trans
    (((L z).le_opNorm a).trans (mul_le_mul_of_nonneg_right (hb z hz) (norm_nonneg a)))

private theorem near {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E → F}
    {m : ℕ} (ha : ContDiff ℝ m a) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ‖a y - a x‖ < ε :=
  (tendsto_iff_norm_sub_tendsto_zero.mp
    (ha.continuous.tendsto x)).eventually (gt_mem_nhds hε)

theorem Tests.lift (h : Tests v L) {m : ℕ} (hL : ContDiff ℝ m L) (x : E) :
    HasFDerivAt v (L x) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hn : ∀ᶠ y in 𝓝 x, ‖L y - L x‖ < ε :=
    near hL x hε
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp hn
  have ht : Tests (fun y ↦ v y - L x y) (fun y ↦ L y - L x) := by
    intro g k y
    exact (h g k y).sub ((point g k).comp (L x)).hasFDerivAt
  filter_upwards [ball_mem_nhds x hr] with y hy
  have hi := ht.estimate hr hε.le (fun z hz ↦ (hb z hz).le) hy
  simp only [map_sub]
  rw [sub_sub_sub_comm]
  exact hi

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
