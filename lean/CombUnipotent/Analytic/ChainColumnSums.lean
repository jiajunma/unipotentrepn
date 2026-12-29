import CombUnipotent.Orbit.JordanDimension

/-! # Ranks and the two column summation formulas -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

theorem chain_nullity_step {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T :
    Module.End ℂ V) (i : ℕ) :
    finrank ℂ (ker (T ^ (i + 1))) = finrank ℂ (ker (T ^ i)) + column T i := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (T ^ i)
  have h2 := LinearMap.finrank_range_add_finrank_ker (T ^ (i + 1))
  have hs := rank_step T i
  simp only [powerRank] at hs
  omega

theorem chain_nullity_sum {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T :
    Module.End ℂ V) (m : ℕ) :
    finrank ℂ (ker (T ^ m)) = ∑ i ∈ Finset.range m, column T i := by
  have haux : ∀ n : ℕ, (∑ i ∈ Finset.range n, column T i) + powerRank T n = finrank ℂ V := by
    intro n
    induction n with
    | zero =>
        simpa using rank_zero T
    | succ n ih =>
        rw [Finset.sum_range_succ]
        have hs := rank_step T n
        omega
  have h := haux m
  have hr : powerRank T m + finrank ℂ (ker (T ^ m)) = finrank ℂ V :=
    (T ^ m).finrank_range_add_finrank_ker
  omega

theorem chain_head_concentration {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} {H : ℕ → Submodule ℂ V} (hh : ∀ i, Head T i (H i)) {j : ℕ} :
    H j = ⊥ ↔ column T j = column T (j + 1) := by
  rw [← Submodule.finrank_eq_zero]
  have h := (hh j).dim
  omega

theorem chain_column_kernel_bound {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] (T : Module.End ℂ V) (i : ℕ) :
    column T i ≤ finrank ℂ (ker T) := by
  exact Submodule.finrank_mono inf_le_left

theorem chain_heads_above_bound {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} {m : ℕ} (ht : T^m = 0) {H : ℕ → Submodule ℂ V} (hh : ∀ i, Head T i (H i))
    {i : ℕ} (hi : m ≤ i) :
    H i = ⊥ := by
  have hpow : T ^ i = 0 := pow_eq_zero_of_le hi ht
  have hc : column T i = 0 := by
    simp [column, hpow]
  have hdim := Jordan.Head.dim (hh i)
  have hfin : finrank ℂ (H i) = 0 := by
    omega
  exact Submodule.finrank_eq_zero.mp hfin

theorem chain_rank_at_most {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T :
    Module.End ℂ V) (i : ℕ) :
    finrank ℂ V ≤ powerRank T i + i * finrank ℂ (ker T) := by
  induction i with
  | zero =>
      rw [rank_zero T]
      simp
  | succ i ih =>
      have hc : column T i ≤ finrank ℂ (ker T) :=
        Submodule.finrank_mono inf_le_left
      rw [rank_step T i] at ih
      rw [Nat.succ_mul]
      omega

theorem chain_rank_remainder {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T
    : Module.End ℂ V) (m : ℕ) :
    (∑ i ∈ Finset.range m, column T i) + powerRank T m = finrank ℂ V := by
  induction m with
  | zero => simp [BMSZ.Orbit.rank_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc, ← BMSZ.Orbit.rank_step T m]
    exact ih

theorem chain_column_dimension {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} {m : ℕ} (ht : T^m = 0) :
    (∑ i ∈ Finset.range m, column T i) = finrank ℂ V := by
  have h (k : ℕ) :
      (∑ i ∈ Finset.range k, column T i) + powerRank T k = finrank ℂ V := by
    induction k with
    | zero =>
      rw [Finset.sum_range_zero, zero_add, BMSZ.Orbit.rank_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, add_assoc, ← rank_step T k]
      exact ih
  have hm := h m
  rw [powerRank, ht, LinearMap.range_zero, finrank_bot, add_zero] at hm
  exact hm

theorem chain_head_count {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T :
    Module.End ℂ V} {H : ℕ → Submodule ℂ V} (hh : ∀ i, Head T i (H i)) (m : ℕ) :
    (∑ i ∈ Finset.range m, finrank ℂ (H i)) + column T m = finrank ℂ (ker T) := by
  induction m with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_add, column, pow_zero]
    change finrank ℂ ↥(ker T ⊓ LinearMap.range (LinearMap.id : V →ₗ[ℂ] V)) = _
    rw [LinearMap.range_id, inf_top_eq]
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc, (hh m).dim, ih]

theorem chain_column_product_partial {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional
    ℂ V] {T : Module.End ℂ V} {H : ℕ → Submodule ℂ V} (hh : ∀ i, Head T i (H i)) {W : Type*}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (U : Module.End ℂ W) (m : ℕ) :
    (∑ i ∈ Finset.range m, finrank ℂ (H i) * finrank ℂ (ker (U ^ (i+1)))) + column T m * finrank
      ℂ (ker (U ^ m)) = ∑ i ∈ Finset.range m, column T i * column U i := by
  induction m with
  | zero =>
    have h0 : ker (U ^ 0) = ⊥ := by
      rw [pow_zero]
      exact LinearMap.ker_id
    rw [h0]
    simp
  | succ m ih =>
    have hnull : finrank ℂ (ker (U ^ (m + 1))) =
        finrank ℂ (ker (U ^ m)) + column U m := by
      have h₁ : powerRank U m + finrank ℂ (ker (U ^ m)) =
          finrank ℂ W :=
        LinearMap.finrank_range_add_finrank_ker (U ^ m)
      have h₂ : powerRank U (m + 1) + finrank ℂ (ker (U ^ (m + 1))) =
          finrank ℂ W :=
        LinearMap.finrank_range_add_finrank_ker (U ^ (m + 1))
      rw [rank_step U m] at h₁
      omega
    simp only [Finset.sum_range_succ]
    rw [← ih, ← (hh m).dim, hnull]
    ring

end BMSZ.Counting.Analytic
