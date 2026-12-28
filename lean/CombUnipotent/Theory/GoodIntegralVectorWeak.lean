import CombUnipotent.Theory.GoodIntegralVectorFrechet

/-! # Recovering continuous values and derivatives from weak smoothness -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.VectorGraph


variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

omit [PolynormableSpace ℂ E] in
/-- A weakly smooth function, restricted to any continuous polar, is a
smooth function into a single Banach space. -/
theorem polar {v : X → E} (h : ∀ l : E →L[ℂ] ℂ, ContDiff ℝ ∞ (l ∘ v))
    (p : Seminorm ℂ E) (hp : Continuous p) :
    ∃ V : X → Profile.Polar p →ᵇ C(Unit,ℂ), ContDiff ℝ ∞ V ∧
      ∀ x l k, V x l k = l.ev (v x) := by
  let : DiscreteTopology (Profile.Polar p) := ⟨rfl⟩
  apply Operator.uniform_bound p (fun x _ ↦ v x)
    (fun i : Profile.Polar p ↦ i.ev.toLinearMap) (fun i ↦ i.bound)
  intro a C ha
  have hc : Continuous a := by
    apply continuous_of_continuousAt_zero a
    rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun y ↦ C * p y) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero,mul_zero] using (hp.tendsto 0).const_mul C
    exact squeeze_zero (fun _ ↦ norm_nonneg _) ha hb
  refine ⟨fun x ↦ (a (v x)) • (1 : C(Unit,ℂ)),
    (h ⟨a,hc⟩).smul contDiff_const,fun x _ ↦ ?_⟩
  exact mul_one _

theorem weak_continuous {v : X → E} (h : ∀ l : E →L[ℂ] ℂ, ContDiff ℝ ∞ (l ∘ v)) :
    Continuous v := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,(PolynormableSpace.withSeminorms ℂ E).tendsto_nhds]
  intro p ε hε
  obtain ⟨V,hv,he⟩ := polar h p.val p.prop
  filter_upwards [Metric.continuousAt_iff'.mp (hv.continuous.continuousAt
    (x := x)) ε hε] with y hy
  obtain ⟨l,hl⟩ := Profile.norming p.val p.prop (v y - v x)
  rw [dist_eq_norm] at hy
  have hle := ((V y - V x) l |>.norm_coe_le_norm ()).trans
    ((V y - V x).norm_coe_le_norm l)
  change p.val _ < _
  change ‖V y l () - V x l ()‖ ≤ _ at hle
  rw [← hl,map_sub,← he y l (),← he x l ()]
  exact hle.trans_lt hy

theorem weak_derivative [CompleteSpace E] {v : ℝ → E}
    (h : ∀ l : E →L[ℂ] ℂ, ContDiff ℝ ∞ (l ∘ v)) :
    ∃ a : E, ∀ l : E →L[ℂ] ℂ, HasDerivAt (l ∘ v) (l a) 0 := by
  have hc : CauchySeq (delta v) := by
    rw [cauchySeq_iff_tendsto,uniformity_eq_comap_nhds_zero_swapped,tendsto_comap_iff,
      (PolynormableSpace.withSeminorms ℂ E).tendsto_nhds]
    intro p ε hε
    obtain ⟨V,hv,he⟩ := polar h p.val p.prop
    have hd : CauchySeq (delta V) := delta_cauchy fun l ↦
      ((l.restrictScalars ℝ).contDiff.comp hv).of_le (by simp)
    rw [cauchySeq_iff_tendsto,uniformity_eq_comap_nhds_zero_swapped,tendsto_comap_iff] at hd
    have h₀ := tendsto_zero_iff_norm_tendsto_zero.mp hd
    filter_upwards [h₀.eventually (gt_mem_nhds hε)] with z hz
    simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,sub_zero]
    obtain ⟨l,hl⟩ := Profile.norming p.val p.prop (delta v z.1 - delta v z.2)
    have ha (n) : l.ev (delta v n) = delta V n l () := by
      simp only [delta,map_smul,map_sub,smul_apply,sub_apply,he]
    change p.val _ < _
    rw [← hl,map_sub,ha,ha]
    exact (((delta V z.1 - delta V z.2) l |>.norm_coe_le_norm ()).trans
      ((delta V z.1 - delta V z.2).norm_coe_le_norm l)).trans_lt hz
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a,fun l ↦ ?_⟩
  have hd := ((h l).differentiable (by simp) 0).hasDerivAt
  have he : Tendsto (delta (l ∘ v)) atTop (𝓝 (l a)) := by
    refine ((l.continuous.tendsto _).comp ha).congr (fun n ↦ ?_)
    simp only [delta,Function.comp_apply,map_smul,map_sub]
  rw [tendsto_nhds_unique he (quotient_limit hd)]
  exact hd

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
