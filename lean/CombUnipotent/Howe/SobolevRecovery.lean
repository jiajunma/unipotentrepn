import CombUnipotent.Howe.SobolevMoment

/-!
# Recovering a seminorm with a specified smoothing error

Use the dyadic step, tail, base and absorption estimates with
the identity map. The error seminorm occurs explicitly in the
conclusion, so its compact word bound is retained.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
open Scale Filter Topology

variable {G E : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : G →* (E →L[ℂ] E)} {n : ℕ} {D : Fin n → E →L[ℂ] E}
  {p q r : Controlled π} {m : ℕ} {C A : ℝ}
  (s : Smoothing π D)

theorem initial_scale (L : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 ∧ 7*t*L ≤ 1/2 := by
  have h : Tendsto (fun t : ℝ ↦ 7*t*L) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((show Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).const_mul 7).mul_const L)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht ht'
  exact ⟨ht.2.le,le_of_lt ht'⟩

theorem tail_bound (a : ScaleBound (ContinuousLinearMap.id ℂ E) p q D m C) (hC : 0 < C)
    (x : E) {b U V : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V)
    (h : ∀ t, 0 < t → t < b → t ≤ 1 ∧ p.p (x - s.approx (m+1) t x) ≤ t^(m+1) * U ∧
      ∀ i, t * q.p (D i (s.approx (m+1) t x)) ≤ V)
    (t : ℝ) (ht : 0 < t) (hb : t < b) :
    q.p (x - s.approx (m+1) t x) ≤ 2*t*(2*C*U + 3*V) := by
  refine dyadic_tail (s.tends q x (m+1) (Nat.succ_pos m)) ?_ t ht hb
  intro z hz hzb
  obtain ⟨hz₁,hz₂,hz₃⟩ := h z hz hzb
  obtain ⟨_,ha,hb⟩ := h _ (half_pos hz) ((half_lt_self hz).trans hzb)
  exact a.step hC hz hz₁ x _ _ hu hv hz₂ ha hz₃ hb

theorem recover (a : ScaleBound (ContinuousLinearMap.id ℂ E) p q D m C) (hC : 0 < C)
    (hA : 0 < A)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, p.p (x - s.approx (m+1) t x) ≤ A * t^(m+1) * r.p x) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ ∀ x, q.p x ≤ U * r.p x + V * p.p x := by
  obtain ⟨L,hL,hl⟩ := s.approx_bound q (m+1)
  obtain ⟨K,hK,hk⟩ := s.approx_bound p (m+1)
  obtain ⟨b,hb,h⟩ := (nhdsGT_basis 0).eventually_iff.mp
    ((initial_scale L).and (he.and (hl.and hk)))
  let t := b/2
  have ht : 0 < t := half_pos hb
  have ht' : t < b := half_lt_self hb
  have ha := h (show t ∈ Set.Ioo 0 b from ⟨ht,ht'⟩)
  refine ⟨8*t*C*A,2*(C/t^m)*K,by positivity,by positivity,fun x ↦ ?_⟩
  have hv := mul_nonneg hL.le (apply_nonneg q.p x)
  have hu := mul_nonneg hA.le (apply_nonneg r.p x)
  have hr := tail_bound s a hC x hu hv (b := b) (by
    intro z hz hz'
    have hz₁ := h (show z ∈ Set.Ioo 0 b from ⟨hz,hz'⟩)
    exact ⟨hz₁.1.1,(hz₁.2.1 x).trans_eq (by ring),(hz₁.2.2.1 x).2⟩) t ht ht'
  have hp := a.base hC ht ha.1.1 (s.approx (m+1) t x) hv
    (ha.2.2.2 x).1 (ha.2.2.1 x).2
  have hx : q.p x ≤ q.p (x-s.approx (m+1) t x) + q.p (s.approx (m+1) t x) := by
    simpa using map_add_le_add q.p (x-s.approx (m+1) t x) (s.approx (m+1) t x)
  exact (absorb hx hr hp (apply_nonneg _ _) ha.1.2).trans_eq (by ring)

end BMSZ.Howe.Sobolev
