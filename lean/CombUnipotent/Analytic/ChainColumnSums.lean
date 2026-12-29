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

end BMSZ.Counting.Analytic
