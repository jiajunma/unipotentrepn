import CombUnipotent.Howe.FrequencyOrders

/-! # Excluding sufficiently small multipliers from the support -/

noncomputable section
namespace BMSZ.Howe.Scale.Frequency
open Filter Topology
open scoped SchwartzMap ContDiff NNReal

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type} [Fintype ι] {s : Set V} {r : ℝ}
  (A : ι → 𝓢(V, ℂ) → 𝓢(V, ℂ)) (ψ : 𝓢(V, ℂ))
  (m : ι → V → ℂ) (ha : ∀ i φ x, A i φ x = m i x * φ x)

include ha in
theorem geometric (hψ : tsupport ψ ⊆ s) (hs : IsCompact s) (hr : 0 < r)
    (hd : ∀ i, ContDiff ℝ ∞ (m i)) (hm : ∀ i, ∀ x ∈ s, ‖m i x‖ ≤ r/2)
    (p : Seminorm ℂ 𝓢(V, ℂ)) (hp : Continuous p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, p (word A ψ w) ≤ C * r^w.length := by
  refine (schwartz_withSeminorms ℂ V ℂ).induction_add_of_continuous (motive := fun p ↦
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, p (word A ψ w) ≤ C * r^w.length) ?_ ?_ ?_ ?_ ?_ hp
  · rintro ⟨k,d⟩
    obtain ⟨C,hc,hC⟩ := derivatives A ψ m ha hψ hs hr hd hm d
    obtain ⟨M, hM⟩ := (hs.image (continuous_norm.pow k)).bddAbove
    refine ⟨max M 0 * C, mul_nonneg (le_max_right _ _) hc, fun w ↦ ?_⟩
    apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
    intro x
    by_cases hx : x ∈ s
    · rw [mul_assoc]
      exact mul_le_mul ((hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (hC w x)
        (norm_nonneg _) (le_max_right _ _)
    have hz : iteratedFDeriv ℝ d (word A ψ w) x = 0 := by
      by_contra h
      exact hx (support A ψ m ha hψ _ (support_iteratedFDeriv_subset d h))
    rw [hz, norm_zero, mul_zero]
    positivity
  · exact ⟨0,le_rfl,fun _ ↦ by simp⟩
  · rintro q u ⟨C,hc,hC⟩ ⟨D,hb,hD⟩
    refine ⟨C+D,add_nonneg hc hb,fun w ↦ ?_⟩
    rw [add_mul]
    exact add_le_add (hC w) (hD w)
  · rintro q u h ⟨C,hc,hC⟩
    exact ⟨C,hc,fun w ↦ (h _).trans (hC w)⟩
  rintro q b ⟨C,hc,hC⟩
  refine ⟨(b:ℝ)*C, mul_nonneg b.val_nonneg hc,fun w ↦ ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC w) b.val_nonneg

def rate (ι : Type) [Fintype ι] : ℝ := 1/(4*((Fintype.card ι:ℝ)+1))

theorem rate_pos : 0 < rate ι := by unfold rate; positivity

theorem rate_small : 2*(Fintype.card ι:ℝ)*rate ι < 1 := by
  rw [rate, ← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
  linarith [show (0:ℝ) ≤ Fintype.card ι by positivity]

include ha in
theorem exclude (hψ : tsupport ψ ⊆ s) (hs : IsCompact s)
    (hd : ∀ i, ContDiff ℝ ∞ (m i)) (hm : ∀ i, ∀ x ∈ s, ‖m i x‖ ≤ rate ι/2)
    (p : Seminorm ℂ 𝓢(V, ℂ)) (hp : Continuous p) (l : 𝓢(V, ℂ) → ℝ)
    (hb : ∀ φ, l φ ≤ p φ) (hl : ∀ φ, l φ ≤ 2 * ∑ i, l (A i φ)) :
    l ψ ≤ 0 := by
  obtain ⟨C,hc,hC⟩ := geometric A ψ m ha hψ hs rate_pos hd hm p hp
  let r := 2*(Fintype.card ι:ℝ)*rate ι
  have hr : 0 ≤ r := mul_nonneg (by positivity) rate_pos.le
  have hu (k : ℕ) (w : List ι) :
      l (word A ψ w) ≤ r^k * (C * (rate ι)^w.length) := by
    induction k generalizing w with
    | zero => simpa using (hb (word A ψ w)).trans (hC w)
    | succ k ih =>
      apply (hl _).trans
      apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
        (s := Finset.univ) (fun i _ ↦ ih (i :: w))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      simp only [List.length_cons, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
      unfold r
      ring
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr rate_small).mul_const C
  rw [zero_mul] at ht
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
  intro k
  simpa [word] using hu k []

end BMSZ.Howe.Scale.Frequency
