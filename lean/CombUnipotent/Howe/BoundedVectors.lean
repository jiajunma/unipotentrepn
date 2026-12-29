import CombUnipotent.Howe.FiniteComparison
import CombUnipotent.Howe.UniformDetection

/-!
# Fixed families of equicontinuous normalized orbits

A seminorm admitting a locally bounded action estimate is controlled
by a continuous orbit norm on each cone whose normalized vectors have
a common modulus of continuity at the identity of the compact group.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.OpenCell.Frechet Analysis.QuotientDual Filter MeasureTheory Topology

section Separation

variable {E : Type} [AddCommGroup E] [Module ℂ E]

theorem normalized_sequence (p q : Seminorm ℂ E) (W : Set E)
    (hs : ∀ (c : ℂ) x, x ∈ W → c • x ∈ W)
    (hn : ¬∃ D : ℝ, 0 < D ∧ ∀ x ∈ W, q x ≤ D * p x) :
    ∃ v : ℕ → E, (∀ n, v n ∈ W) ∧ (∀ n, q (v n) = 1) ∧
      Tendsto (fun n ↦ p (v n)) atTop (𝓝 0) := by
  push Not at hn
  have he (n : ℕ) : ∃ v ∈ W, q v = 1 ∧ p v ≤ 1 / ((n:ℝ) + 1) := by
    have h : 0 < (n:ℝ) + 1 := by positivity
    obtain ⟨x, hx, hx'⟩ := hn _ h
    have hp := (mul_nonneg h.le (apply_nonneg p x)).trans_lt hx'
    let c : ℂ := ((q x)⁻¹ : ℝ)
    have hc : ‖c‖ = (q x)⁻¹ := (Complex.norm_real _).trans
      (Real.norm_of_nonneg (inv_pos.mpr hp).le)
    refine ⟨c • x, hs c x hx, ?_, ?_⟩
    · rw [map_smul_eq_mul, hc, inv_mul_cancel₀ hp.ne']
    rw [map_smul_eq_mul, hc, inv_mul_le_iff₀ hp, ← mul_div_assoc, mul_one,
      le_div_iff₀ h, mul_comm]
    exact hx'.le
  choose v hv he hb using he
  exact ⟨v, hv, he, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ apply_nonneg _ _) hb⟩

end Separation

variable {G K E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)} {i : K →* G}

omit [IsTopologicalGroup G] [T2Space K] [CompactSpace K] [PolynormableSpace ℂ E]
  [FirstCountableTopology E] [CompleteSpace E] in
theorem equicontinuous_coefficients (b : Controlled π) {v : ℕ → E}
    (L : ℕ → E →L[ℂ] ℂ) (hL : ∀ n y, ‖L n y‖ ≤ b.p y)
    (hm : ∀ ε > (0:ℝ), ∀ᶠ k in 𝓝 (1:K), ∀ n, b.p (π (i k)⁻¹ (v n) - v n) < ε) :
    Equicontinuous (fun n k ↦ L n (π (i k)⁻¹ (v n))) := by
  intro k
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have ht : Tendsto (fun u ↦ u * k⁻¹) (𝓝 k) (𝓝 1) := by
    simpa using (show Continuous (fun u : K ↦ u * k⁻¹) from continuous_id.mul continuous_const).tendsto k
  have hc := b.pos (i k)⁻¹
  filter_upwards [ht.eventually (hm _ (div_pos hε hc))] with u hu n
  rw [dist_comm, dist_eq_norm, ← map_sub]
  apply (hL _ _).trans_lt
  have e : π (i u)⁻¹ (v n) - π (i k)⁻¹ (v n) =
      π (i k)⁻¹ (π (i (u*k⁻¹))⁻¹ (v n) - v n) := by
    rw [map_sub, ← mul_apply_eq_comp, ← map_mul, map_mul i, map_inv i, mul_inv_rev,
      inv_inv, inv_mul_cancel_left]
  rw [e]
  exact (b.bound _ _).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hc).mp (hu n))

variable [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]

theorem cone_bound [T2Space E] (a b : Controlled π) (hp : ∀ x, a.p x = 0 → x = 0)
    (hi : Continuous i) (h : ∀ x, Continuous fun k ↦ π (i k)⁻¹ x)
    (adm : Admissible dk i (fun g ↦ π g))
    (W : Set E) (hs : ∀ (c : ℂ) x, x ∈ W → c • x ∈ W)
    (hm : ∀ ε > (0:ℝ), ∀ᶠ k in 𝓝 (1:K), ∀ x ∈ W, b.p x = 1 →
      b.p (π (i k)⁻¹ x - x) < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ W, b.p x ≤ D * a.p x := by
  by_contra hn
  obtain ⟨v, hv, he, ht⟩ := normalized_sequence a.p b.p W hs hn
  choose L hL hl using fun n ↦ norming b.cont (v n)
  let F (n : ℕ) (k : K) := L n (π (i k)⁻¹ (v n))
  have hc (n : ℕ) : Continuous (F n) := (L n).continuous.comp (h (v n))
  obtain ⟨C, hC⟩ := (isCompact_range (b.continuous.comp hi.inv)).bddAbove
  refine zero_test (dk := dk) F hc (equicontinuous_coefficients b L hL ?_)
    (C := C) ?_ ?_ ?_
  · intro ε hε
    filter_upwards [hm ε hε] with k hk n
    exact hk (v n) (hv n) (he n)
  · intro n k
    apply (hL _ _).trans
    apply (b.bound _ _).trans
    rw [he, mul_one]
    exact hC (Set.mem_range_self k)
  · intro n
    simp only [F, map_one, inv_one, one_apply_eq_self, hl, he]
  intro κ hκ hf
  obtain ⟨A, D, _, hD, hA⟩ := finite_average_bound dk a b hp hi h adm hκ hf
  have ht' : Tendsto (fun n ↦ D * a.p (v n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul D
  apply squeeze_zero_norm _ ht'
  intro n
  have e := (hA (v n) (L n)).2
  simp only [map_smul, smul_eq_mul] at e
  exact (congrArg norm e.symm).trans_le ((hL _ _).trans (hD _))

end BMSZ.Howe.Scale
