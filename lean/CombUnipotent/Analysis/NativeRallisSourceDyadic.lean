import CombUnipotent.Analysis.NativeRallisSourceMoments

/-! # Dyadic recovery with the controlling seminorm in a prescribed family -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  {π : G →* (E →L[ℂ] E)} {n : ℕ} {D : Fin n → E →L[ℂ] E}

variable {P : BMSZ.Howe.Scale.Controlled π → Prop}

theorem Next.recovers (b : Next D P) (c : Coordinates G B n)
    (hs : ∀ x, Continuous fun g ↦ π g x) (hd : ∀ j, Generates π (c.d j) (D j))
    (p q : BMSZ.Howe.Scale.Controlled π) (hp : P p)
    (h : PowerBound (.id ℂ E) p q D) :
    ∃ s, P s ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, q.p x ≤ C * s.p x := by
  let S := InducedEstimate.target_smoothing c hs hd
  let R := S
  let T := ContinuousLinearMap.id ℂ E
  obtain ⟨m, C, hC, a⟩ := h.scale
  obtain ⟨s,A,hP,h₀,ha,hA⟩ := b.moments c hs hd p hp (m+1)
  obtain ⟨L, hl, hL⟩ := S.approx_bound q (m+1)
  obtain ⟨K, hk, hK⟩ := R.approx_bound p (m+1)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 ∧ 7*t*L ≤ 1/2 := by
    have hv : Tendsto (fun t : ℝ ↦ 7*t*L) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((show Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).const_mul 7).mul_const L)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
      hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht he'
    exact ⟨ht.2.le, le_of_lt he'⟩
  obtain ⟨b, hb, hsmall⟩ := (nhdsGT_basis 0).eventually_iff.mp
    (ht.and (hA.and (hL.and hK)))
  let t := b/2
  have ht₀ : 0 < t := half_pos hb
  have ht₁ : t < b := half_lt_self hb
  have hi := hsmall (show t ∈ Set.Ioo 0 b from ⟨ht₀, ht₁⟩)
  have h₂ : 0 < 8*t*C*A := by positivity
  have h₃ : 0 < 2*(C/t^m)*K := by positivity
  refine ⟨s,hP,8*t*C*A + 2*(C/t^m)*K,add_pos h₂ h₃,fun x ↦ ?_⟩
  let y (u) := S.approx (m+1) u x
  have hy (u) : T (y u) = R.approx (m+1) u (T x) := rfl
  have hd (u : ℝ) (hu : 0 < u) (hu' : u < b) :
      p.p (T x - T (y u)) ≤ u^(m+1) * (A * s.p (T x)) ∧
      ∀ j, u * q.p (D j (y u)) ≤ L * q.p x := by
    have hi' := hsmall (show u ∈ Set.Ioo 0 b from ⟨hu, hu'⟩)
    rw [hy]
    exact ⟨(hi'.2.1 (T x)).trans_eq (by ring), (hi'.2.2.1 x).2⟩
  have hv : 0 ≤ L * q.p x := mul_nonneg hl.le (apply_nonneg _ _)
  have hu : 0 ≤ A * s.p (T x) := mul_nonneg ha.le (apply_nonneg _ _)
  have htail : q.p (x-y t) ≤ 2*t*(2*C*(A*s.p (T x)) + 3*(L*q.p x)) := by
    refine dyadic_tail (u := fun u ↦ q.p (x-y u))
      (S.tends q x _ (Nat.succ_pos m)) ?_ t ht₀ ht₁
    intro u hu₀ hu₁
    have hj := hd u hu₀ hu₁
    have hj' := hd _ (half_pos hu₀) ((half_lt_self hu₀).trans hu₁)
    exact a.step hC hu₀ (hsmall ⟨hu₀, hu₁⟩).1.1 x _ _ hu hv hj.1 hj'.1 hj.2 hj'.2
  have hp : p.p (T (y t)) ≤ K * p.p (T x) := by
    rw [hy]
    exact (hi.2.2.2 (T x)).1
  have hbase := a.base hC ht₀ hi.1.1 _ hv hp (hd t ht₀ ht₁).2
  have hx : q.p x ≤ q.p (x-y t) + q.p (y t) := by
    simpa using map_add_le_add q.p (x-y t) (y t)
  apply (absorb hx htail hbase (apply_nonneg _ _) hi.1.2).trans
  change _ ≤ _ * s.p (T x)
  linarith only [mul_le_mul_of_nonneg_left (h₀ (T x)) h₃.le]

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
