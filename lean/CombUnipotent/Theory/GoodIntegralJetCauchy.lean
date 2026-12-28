import CombUnipotent.Theory.GoodIntegralJetSlope

/-! # Completeness gives a vector right derivative in the original topology -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology
open scoped Classical

namespace Directional.Profile

variable {W : Type} [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
open scoped ContDiff
open BoundedContinuousFunction

variable {G H E F : Type} [Group G] [Group H] [TopologicalSpace H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} (M : Induction.Model H H F W χ ρ)

namespace SmoothSection
variable {M} (h : SmoothSection M)
  {K : Type} [TopologicalSpace K] [CompactSpace K] {I : Type} (P : I → Probe M K)
  (hr : ∀ g y, M.b g y = y * g)
  (ht : WithSeminorms (fun i ↦ h.norm (P i)))

include hr ht in
theorem cauchy (w : W) (d : Axis H) :
    CauchySeq (delta (fun t ↦ M.R (d.val t) w)) := by
  rw [cauchySeq_iff_tendsto,uniformity_eq_comap_nhds_zero_swapped,
    tendsto_comap_iff,ht.tendsto_nhds]
  intro i ε hε
  obtain ⟨v,hv,he⟩ := h.path (P i) hr w d
  have hc : CauchySeq (delta v) := delta_cauchy fun L ↦
    ((L.restrictScalars ℝ).contDiff.comp hv).of_le (by simp)
  rw [cauchySeq_iff_tendsto,uniformity_eq_comap_nhds_zero_swapped,tendsto_comap_iff] at hc
  have h₀ := tendsto_zero_iff_norm_tendsto_zero.mp hc
  filter_upwards [h₀.eventually (gt_mem_nhds hε)] with z hz
  simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,sub_zero]
  exact (h.slope_bound (P i) w d v he _ _).trans_lt hz

variable [CompleteSpace W]

include hr ht in
theorem derivative : VectorDerivatives M := by
  intro d hd w
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (h.cauchy P hr ht w ⟨d,hd⟩)
  refine ⟨v,fun y l ↦ ?_⟩
  have ha := h.values w l [] ⟨d,hd⟩ y
  have hc := (((l.comp (M.fib.ev y)).continuous.tendsto _).comp hv)
  have ht : Tendsto (delta (fun t ↦ l (M.fib.ev y (M.R (d t) w)))) atTop
      (𝓝 (l (M.fib.ev y v))) := by
    refine hc.congr (fun n ↦ ?_)
    simp only [Function.comp_def,delta,ContinuousLinearMap.comp_apply,map_smul,map_sub]
  simp only [M.rightW,hr] at ht ⊢
  rw [tendsto_nhds_unique ht (quotient_limit ha)]
  exact ha

end SmoothSection
end Directional.Profile

end BMSZ.Theory.GoodIntegral
