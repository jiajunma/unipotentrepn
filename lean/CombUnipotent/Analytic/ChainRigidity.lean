import CombUnipotent.Analytic.ChainOrder
import CombUnipotent.Analytic.ChainRankProfile
import CombUnipotent.Analytic.ChainLoci

/-! # Rigidity and parity of the square sum under specialization -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Orbit BMSZ.Orbit.Jordan Module LinearMap

theorem chain_order_square_interval {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T U : Module.End ℂ V} (h : ∀ i, powerRank U i ≤ powerRank T i) (m : ℕ) :
    (∑ i ∈ Finset.range m, column T i ^ 2) ≤ (∑ i ∈ Finset.range m, column T i * column U i) ∧
      (∑ i ∈ Finset.range m, column T i * column U i) ≤ (∑ i ∈ Finset.range m, column U i ^ 2)
      := by
  have h₁ := chain_order_pairing h T m
  have h₂ := chain_order_pairing h U m
  constructor
  · simpa only [pow_two] using h₁
  · calc
      (∑ i ∈ Finset.range m, column T i * column U i) =
          ∑ i ∈ Finset.range m, column U i * column T i := by
            apply Finset.sum_congr rfl
            intro i hi
            exact mul_comm _ _
      _ ≤ ∑ i ∈ Finset.range m, column U i * column U i := h₂
      _ = ∑ i ∈ Finset.range m, column U i ^ 2 := by
            simp only [pow_two]

theorem chain_order_square_mono {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T U : Module.End ℂ V} (h : ∀ i, powerRank U i ≤ powerRank T i) (m : ℕ) :
    (∑ i ∈ Finset.range m, column T i ^ 2) ≤ (∑ i ∈ Finset.range m, column U i ^ 2) := by
  have h₁ := chain_order_pairing h T m
  have h₂ := chain_order_pairing h U m
  simp only [pow_two]
  refine le_trans h₁ ?_
  calc
    (∑ i ∈ Finset.range m, column T i * column U i) =
        ∑ i ∈ Finset.range m, column U i * column T i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact mul_comm _ _
    _ ≤ ∑ i ∈ Finset.range m, column U i * column U i := h₂

theorem chain_pair_symmetric_eq {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T U : Module.End ℂ V} (m : ℕ) :
    2 * (∑ i ∈ Finset.range m, column T i * column U i) = (∑ i ∈ Finset.range m, column T i ^ 2)
      + (∑ i ∈ Finset.range m, column U i ^ 2) ↔ ∀ i < m, column T i = column U i := by
  constructor
  · intro h
    exact chain_pair_square_rigid m (column T) (column U) (le_of_eq h.symm)
  · intro h
    calc
      2 * (∑ i ∈ Finset.range m, column T i * column U i) =
          ∑ i ∈ Finset.range m, 2 * (column T i * column U i) := by
            rw [Finset.mul_sum]
      _ = ∑ i ∈ Finset.range m, (column T i ^ 2 + column U i ^ 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [h i (Finset.mem_range.mp hi)]
            ring
      _ = (∑ i ∈ Finset.range m, column T i ^ 2) +
          (∑ i ∈ Finset.range m, column U i ^ 2) := by
            rw [Finset.sum_add_distrib]

theorem chain_order_square_columns {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T U : Module.End ℂ V} (h : ∀ i, powerRank U i ≤ powerRank T i) (m : ℕ) (he : (∑ i ∈
    Finset.range m, column T i ^ 2) = (∑ i ∈ Finset.range m, column U i ^ 2)) :
    ∀ i < m, column T i = column U i := by
  have h₁ := chain_order_pairing h T m
  have h₂ := chain_order_pairing h U m
  have hcomm : (∑ i ∈ Finset.range m, column U i * column T i) =
      ∑ i ∈ Finset.range m, column T i * column U i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Nat.mul_comm _ _
  rw [hcomm] at h₂
  have h1' : (∑ i ∈ Finset.range m, column T i ^ 2) ≤
      ∑ i ∈ Finset.range m, column T i * column U i := by
    simpa only [← pow_two] using h₁
  have h2' : (∑ i ∈ Finset.range m, column T i * column U i) ≤
      ∑ i ∈ Finset.range m, column U i ^ 2 := by
    simpa only [← pow_two] using h₂
  apply chain_pair_square_rigid m (column T) (column U)
  omega

theorem chain_order_square_equality {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T U : Module.End ℂ V} (h : ∀ i, powerRank U i ≤ powerRank T i) {m : ℕ} (ht : T ^ m = 0) :
    (∑ i ∈ Finset.range m, column T i ^ 2) = (∑ i ∈ Finset.range m, column U i ^ 2) ↔ ∀ k,
      powerRank T k = powerRank U k := by
  constructor
  · intro heq
    have hmix : (∑ i ∈ Finset.range m, column T i ^ 2) ≤
        ∑ i ∈ Finset.range m, column T i * column U i := by
      simpa only [pow_two] using (chain_order_pairing h T m)
    have hcol : ∀ i < m, column T i = column U i := by
      apply chain_pair_square_rigid m (column T) (column U)
      omega
    have hcolall : ∀ n, column T n = column U n :=
      fun n => chain_order_finite_test h ht hcol n
    exact fun k => chain_order_rank_recovery hcolall k
  · intro hrank
    simpa only [chain_order_column_recovery hrank]

theorem chain_square_parity {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T :
    Module.End ℂ V) (m : ℕ) :
    (∑ i ∈ Finset.range m, column T i ^ 2) % 2 = (∑ i ∈ Finset.range m, column T i) % 2 := by
  have hpar : ∀ x : ℕ, x ^ 2 % 2 = x % 2 := by
    intro x
    rw [pow_two, Nat.mul_mod]
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hx with hx | hx <;> simp [hx]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hx := hpar (column T m)
    omega

theorem chain_square_linear_gap {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (m : ℕ) :
    ∃ k : ℕ, (∑ i ∈ Finset.range m, column T i ^ 2) = (∑ i ∈ Finset.range m, column T i) + 2 * k
      := by
  have haux : ∀ x : ℕ, ∃ j : ℕ, x ^ 2 = x + 2 * j := by
    intro x
    induction x with
    | zero => exact ⟨0, by norm_num⟩
    | succ x ih =>
      obtain ⟨j, hj⟩ := ih
      refine ⟨j + x, ?_⟩
      show (x + 1) ^ 2 = (x + 1) + 2 * (j + x)
      nlinarith
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨j, hj⟩ := haux (column T m)
    refine ⟨k + j, ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hk, hj]
    ring

theorem chain_order_square_orbit {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T U : Module.End ℂ V} (h : ∀ i, powerRank U i ≤ powerRank T i) {m : ℕ} (ht : T ^ m = 0) (he :
    (∑ i ∈ Finset.range m, column T i ^ 2) = (∑ i ∈ Finset.range m, column U i ^ 2)) :
    U ∈ chainOrbit T := by
  have hpair := chain_order_pairing h T m
  have hcolm : ∀ i < m, column T i = column U i := by
    apply chain_pair_square_rigid m (column T) (column U)
    simp only [sq] at he ⊢
    omega
  have hcol : ∀ i, column T i = column U i := fun i =>
    chain_order_finite_test h ht hcolm i
  have hrank : ∀ k, powerRank T k = powerRank U k := fun k =>
    chain_order_rank_recovery hcol k
  exact Jordan.similar_of_ranks ⟨m, ht⟩ ⟨m, chain_order_nilpotent h ht⟩ hrank

end BMSZ.Counting.Analytic
