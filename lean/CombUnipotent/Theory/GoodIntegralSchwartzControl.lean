import CombUnipotent.Theory.GoodIntegralSchwartzUniform

/-! # Continuous majorants and the uniform mean-value estimate -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {X Y : Type} [TopologicalSpace X] [NormedAddCommGroup Y]

/-- Norm control by a continuous majorant. No assertion of continuity
of the vector-valued function is built into this condition. -/
def Controlled (f : X → Y) : Prop := ∃ b : X → ℝ, Continuous b ∧ ∀ x, ‖f x‖ ≤ b x

theorem majorize {f : X → Y} (h : Continuous f) : Controlled f :=
  ⟨_,h.norm,fun _ ↦ le_rfl⟩

theorem Controlled.add {f g : X → Y} (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun x ↦ f x + g x) := by
  obtain ⟨b,hb,h₁⟩ := hf
  obtain ⟨c,hc,h₂⟩ := hg
  exact ⟨_,hb.add hc,fun x ↦ (norm_add_le _ _).trans (add_le_add (h₁ x) (h₂ x))⟩

theorem Controlled.bilin [NormedSpace ℝ Y] {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : X → Y} {g : X → A} (hf : Controlled f) (hg : Controlled g)
    (L : Y →L[ℝ] A →L[ℝ] B) : Controlled (fun x ↦ L (f x) (g x)) := by
  obtain ⟨b,hb,h₁⟩ := hf
  obtain ⟨c,hc,h₂⟩ := hg
  refine ⟨fun x ↦ ‖L‖ * b x * c x,(continuous_const.mul hb).mul hc,fun x ↦ ?_⟩
  exact ((L (f x)).le_opNorm _).trans (mul_le_mul
    ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h₁ x) (norm_nonneg L))) (h₂ x)
    (norm_nonneg _) (mul_nonneg (norm_nonneg L) ((norm_nonneg (f x)).trans (h₁ x))))

variable {G : Type} [TopologicalSpace G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Type} [TopologicalSpace K] [CompactSpace K]
  {v : E → G →ᵇ C(K,ℂ)} {L : E → E →L[ℝ] G →ᵇ C(K,ℂ)}

open Metric

theorem Tests.continuous (h : Tests v L) (hL : Controlled L) : Continuous v := by
  obtain ⟨b,hb,h₁⟩ := hL
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx : 0 < b x + 1 := by linarith [(norm_nonneg (L x)).trans (h₁ x)]
  have hn : ∀ᶠ y in 𝓝 x, b y < b x + 1 :=
    (hb.tendsto _).eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r,hr,hb'⟩ := eventually_nhds_iff_ball.mp hn
  change Tendsto v (𝓝 x) (𝓝 (v x))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g := fun y ↦ (b x + 1) * ‖y - x‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [ball_mem_nhds x hr] with y hy
    exact h.estimate hr hx.le (fun z hz ↦ (h₁ z).trans (hb' z hz).le) hy
  · simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp
      (show Tendsto (fun y ↦ y) (𝓝 x) (𝓝 x) from tendsto_id)).const_mul (b x + 1)

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
