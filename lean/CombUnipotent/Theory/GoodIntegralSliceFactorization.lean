import CombUnipotent.Theory.GoodIntegralSliceFrame

/-! # A matrix product chart adapted to the given subgroup -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Slice

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {B : G →* (D →L[ℝ] D)}
  {S : Subgroup G} {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local product with the given subgroup on the left. The factor
on the right will supply representatives of left cosets. -/
structure Factorization (B : G →* (D →L[ℝ] D)) (S : Subgroup G) (F E : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  q : F → S
  u : E → G
  v : (D →L[ℝ] D) → F × E
  q_zero : q 0 = 1
  u_zero : u 0 = 1
  u_continuous : Continuous u
  u_smooth : ContDiff ℝ ∞ (graph B ∘ u)
  v_zero : v 1 = 0
  v_smooth : ContDiffAt ℝ ω v 1
  retraction : ∀ᶠ g in 𝓝 1, (q (v (B g)).1).val * u (v (B g)).2 = g
  inverse : ∀ᶠ z : F × E in 𝓝 0, v (B ((q z.1).val * u z.2)) = z
  subgroup : ∀ U ∈ 𝓝 (0 : F), ∀ᶠ s : S in 𝓝 1, ∃ x ∈ U, q x = s

variable [T2Space G] [FiniteDimensional ℝ D] {V : Submodule ℝ (D →L[ℝ] D)}
  {T : Submodule ℝ (D →L[ℝ] D)}
  {q : T → S} {u : V → G}
  [CompleteSpace E]

set_option backward.isDefEq.respectTransparency false in
theorem Model.factorization (m : Model B V) (n : Model (B.comp S.subtype) T)
    (e : (↥T × E) ≃L[ℝ] ↥V) (he : ∀ x, (e (x,0)).val = x.val) :
    Nonempty (Factorization B S (↥T) E) := by
  obtain ⟨q,hq,dq,⟨cq⟩⟩ := n.chart
  obtain ⟨u,hu,du,_⟩ := m.chart
  have := FiniteDimensional.completeSpace ℝ D
  have := FiniteDimensional.completeSpace ℝ T
  let l : E →L[ℝ] (↥V) := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (↥T) E)
  let t : E → G := u ∘ l
  let w (z : ↥T × E) := (q z.1).val * t z.2
  have h₀ : t 0 = 1 := by rw [show t 0 = u (l 0) from rfl,map_zero,hu.zero]
  have hc : Continuous w := (continuous_subtypeVal.comp (hq.continuous.comp continuous_fst)).mul
    ((hu.continuous.comp l.continuous).comp continuous_snd)
  have hz : w 0 = 1 := by
    change (q 0).val * t 0 = 1
    simp [hq.zero,h₀]
  have hb := m.proper.continuous
  have hb' := n.proper.continuous
  have hw : ContDiff ℝ ω (B ∘ w) := by
    simp only [w,Function.comp_def,map_mul]
    have hl : ContDiff ℝ ω (fun z : ↥T × E ↦ l z.2) := e.contDiff.comp (contDiff_const.prodMk contDiff_snd)
    exact ((analytic_word hb' hq).comp contDiff_fst).mul
      ((analytic_word hb hu).comp hl)
  have hg : ContDiff ℝ ∞ (graph B ∘ t) := by
    have a := hu.matrix (R := B) (fun _ h ↦ line_regular hb h)
    exact (a.1.comp l.contDiff).prodMk (a.2.comp l.contDiff)
  have dc := derivative e he hq.zero hu.zero dq du
  obtain ⟨c⟩ := m.frame e (u := w) dc
  obtain ⟨v,hv,hs,hr,hi⟩ := analytic_inverse c hb hc hz hw
  refine ⟨⟨q,t,v,hq.zero,h₀,hu.continuous.comp l.continuous,hg,hv,hs,hr,hi,?_⟩⟩
  intro U hU
  obtain ⟨p,hp,hc',hf,_⟩ := cq.inverse hb'.continuousAt hq.continuous.continuousAt hq.zero
  have ht : Tendsto p (𝓝 1) (𝓝 0) := hp ▸ hc'.tendsto
  filter_upwards [hf,ht hU] with s hs h
  exact ⟨p s,h,hs⟩

end Slice

end BMSZ.Theory.GoodIntegral.Directional
