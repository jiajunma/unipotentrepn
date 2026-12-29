import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import CombUnipotent.Analytic.ChainColumnSums

/-! # Evaluation space dimensions and column pairings -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Orbit BMSZ.Orbit.Jordan Module LinearMap

theorem chain_head_dimension_sum {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} {m : ℕ} (ht : T^m = 0) {H : ℕ → Submodule ℂ V} (hh : ∀ i, Head T i (H i))
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (U : Module.End ℂ W) :
    (∑ i ∈ Finset.range m, finrank ℂ (H i) * finrank ℂ (ker (U ^ (i+1)))) = ∑ i ∈ Finset.range
      m, column T i * column U i := by
  have hcol : column T m = 0 := by
    rw [column, ht, LinearMap.range_zero, inf_bot_eq, finrank_bot]
  have h := chain_column_product_partial hh U m
  rw [hcol, zero_mul, add_zero] at h
  exact h

theorem chain_head_total {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T :
    Module.End ℂ V} {m : ℕ} (ht : T^m = 0) {H : ℕ → Submodule ℂ V} (hh : ∀ i, Head T i (H i)) :
    (∑ i ∈ Finset.range m, finrank ℂ (H i)) = finrank ℂ (ker T) := by
  have h := chain_head_count hh m
  rw [column, ht, LinearMap.range_zero, inf_bot_eq, finrank_bot, add_zero] at h
  exact h

theorem chain_kernel_cap {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T :
    Module.End ℂ V) (m : ℕ) :
    finrank ℂ (ker (T ^ m)) ≤ m * finrank ℂ (ker T) := by
  have h := chain_rank_at_most T m
  have hr : powerRank T m + finrank ℂ (ker (T ^ m)) = finrank ℂ V := by
    exact (T ^ m).finrank_range_add_finrank_ker
  omega

theorem chain_column_pair_bound {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} {m : ℕ} (ht : T^m = 0) {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (U : Module.End ℂ W) :
    (∑ i ∈ Finset.range m, column T i * column U i) ≤ finrank ℂ V * finrank ℂ (ker U) := by
  rw [← chain_column_dimension ht, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (chain_column_kernel_bound U i)

theorem chain_square_kernel_cap {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} {m : ℕ} (ht : T^m = 0) :
    (∑ i ∈ Finset.range m, column T i ^ 2) ≤ finrank ℂ V * finrank ℂ (ker T) := by
  rw [← chain_column_dimension ht, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [pow_two]
  exact Nat.mul_le_mul (le_refl _) (chain_column_kernel_bound T i)

theorem chain_head_last_test {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T
    : Module.End ℂ V} {m : ℕ} (ht : T^m = 0) {H : ℕ → Submodule ℂ V} (hh : ∀ i, Head T i (H i)) (i
    : ℕ) (hi : i+1 = m) :
    finrank ℂ (H i) = powerRank T i := by
  have hcol : column T (i + 1) = 0 := by
    rw [hi]
    simp [column, ht]
  have hpow : powerRank T (i + 1) = 0 := by
    rw [hi]
    simp [powerRank, ht]
  have hdim := (hh i).dim
  have hstep := rank_step T i
  omega

theorem chain_kernel_width_growth {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] (T : Module.End ℂ V) (k : ℕ) :
    finrank ℂ (ker (T ^ (k+2))) + finrank ℂ (ker (T ^ k)) ≤ 2 * finrank ℂ (ker (T ^ (k+1))) := by
  have h₁ : finrank ℂ (ker (T ^ (k + 1))) =
      finrank ℂ (ker (T ^ k)) + column T k :=
    chain_nullity_step T k
  have h₂ : finrank ℂ (ker (T ^ (k + 2))) =
      finrank ℂ (ker (T ^ (k + 1))) + column T (k + 1) :=
    chain_nullity_step T (k + 1)
  have h₃ : column T (k + 1) ≤ column T k :=
    column_antitone T k.le_succ
  omega

theorem chain_head_second_difference {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional
    ℂ V] {T : Module.End ℂ V} {i : ℕ} {P : Submodule ℂ V} (hp : Head T i P) :
    finrank ℂ P + 2 * powerRank T (i+1) = powerRank T i + powerRank T (i+2) := by
  have h1 := rank_step T i
  have h2 : powerRank T (i + 1) = column T (i + 1) + powerRank T (i + 2) := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using rank_step T (i + 1)
  have h3 := hp.dim
  omega

theorem chain_value_dimension {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (H
    : ℕ → Submodule ℂ V) (m : ℕ) {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (U : Module.End ℂ W) :
    finrank ℂ (∀ i : Fin m, H i.val →ₗ[ℂ] ker (U ^ (i.val+1))) = ∑ i ∈ Finset.range m, finrank ℂ
      (H i) * finrank ℂ (ker (U ^ (i+1))) := by
  rw [finrank_pi_fintype]
  simp_rw [Module.finrank_linearMap]
  exact Fin.sum_univ_eq_sum_range
    (fun i ↦ finrank ℂ (H i) * finrank ℂ (ker (U ^ (i + 1)))) m

theorem chain_column_pair_zero_target {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional
    ℂ V] {T : Module.End ℂ V} {m : ℕ} (ht : T^m = 0) {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] :
    (∑ i ∈ Finset.range m, column T i * column (0 : Module.End ℂ W) i) = finrank ℂ (ker T) *
      finrank ℂ W := by
  choose H hh using Jordan.exists_head T
  have hcol : column T m = 0 := by
    rw [column, ht, LinearMap.range_zero, inf_bot_eq, finrank_bot]
  have hker (i : ℕ) :
      finrank ℂ (ker ((0 : Module.End ℂ W) ^ (i + 1))) = finrank ℂ W := by
    rw [zero_pow (Nat.succ_ne_zero i), ker_zero, finrank_top]
  have hp := chain_column_product_partial hh (0 : Module.End ℂ W) m
  rw [hcol, zero_mul, add_zero] at hp
  have hc := chain_head_count hh m
  rw [hcol, add_zero] at hc
  simp_rw [hker] at hp
  rw [← Finset.sum_mul, hc] at hp
  exact hp.symm

end BMSZ.Counting.Analytic
