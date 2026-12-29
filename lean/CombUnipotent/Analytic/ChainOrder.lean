import CombUnipotent.Analytic.ChainColumnSums

/-! # Power rank inequalities and the column pairing -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Orbit BMSZ.Orbit.Jordan Module LinearMap

theorem chain_rank_order_iff {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T
    U : Module.End ℂ V} :
    (∀ i, powerRank U i ≤ powerRank T i) ↔ ∀ i, finrank ℂ (ker (T ^ i)) ≤ finrank ℂ (ker (U ^
      i)) := by
  constructor
  · intro h i
    have h' := h i
    have hu := finrank_range_add_finrank_ker (U ^ i)
    have ht := finrank_range_add_finrank_ker (T ^ i)
    unfold powerRank at h'
    omega
  · intro h i
    have h' := h i
    have hu := finrank_range_add_finrank_ker (U ^ i)
    have ht := finrank_range_add_finrank_ker (T ^ i)
    unfold powerRank
    omega

theorem chain_order_partial {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T U
    : Module.End ℂ V} (h : ∀ i, powerRank U i ≤ powerRank T i) (m : ℕ) :
    (∑ i ∈ Finset.range m, column T i) ≤ ∑ i ∈ Finset.range m, column U i := by
  have hT := chain_rank_remainder T m
  have hU := chain_rank_remainder U m
  have hm := h m
  omega

theorem chain_order_nilpotent {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T
    U : Module.End ℂ V} (h : ∀ i, powerRank U i ≤ powerRank T i) {m : ℕ} (ht : T ^ m = 0) :
    U ^ m = 0 := by
  have hTm : powerRank T m = 0 := by
    simp [powerRank, ht]
  have hUm : powerRank U m = 0 :=
    Nat.eq_zero_of_le_zero (by simpa [hTm] using h m)
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hUm)

theorem chain_order_pairing {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T U
    : Module.End ℂ V} (h : ∀ i, powerRank U i ≤ powerRank T i) {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (S : Module.End ℂ W) (m : ℕ) :
    (∑ i ∈ Finset.range m, column S i * column T i) ≤ ∑ i ∈ Finset.range m, column S i * column
      U i := by
  choose H hh using Jordan.exists_head S
  have hnull : ∀ i, finrank ℂ (ker (T ^ i)) ≤ finrank ℂ (ker (U ^ i)) := by
    intro i
    have hTi := LinearMap.finrank_range_add_finrank_ker (T ^ i)
    have hUi := LinearMap.finrank_range_add_finrank_ker (U ^ i)
    have hi := h i
    unfold powerRank at hi
    omega
  rw [← chain_column_product_partial hh T m,
    ← chain_column_product_partial hh U m]
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro i hi
    exact Nat.mul_le_mul (Nat.le_refl _) (hnull (i + 1))
  · exact Nat.mul_le_mul (Nat.le_refl _) (hnull m)

theorem chain_order_rank_recovery {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T U : Module.End ℂ V} (h : ∀ i, column T i = column U i) (n : ℕ) :
    powerRank T n = powerRank U n := by
  have hT := chain_rank_remainder T n
  have hU := chain_rank_remainder U n
  simp_rw [h] at hT
  omega

theorem chain_order_column_recovery {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T U : Module.End ℂ V} (h : ∀ i, powerRank T i = powerRank U i) (n : ℕ) :
    column T n = column U n := by
  have hT := rank_step T n
  have hU := rank_step U n
  rw [h n, h (n + 1)] at hT
  omega

theorem chain_order_finite_test {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T U : Module.End ℂ V} (h : ∀ i, powerRank U i ≤ powerRank T i) {m : ℕ} (ht : T ^ m = 0) (he :
    ∀ i < m, column T i = column U i) (n : ℕ) :
    column T n = column U n := by
  by_cases hn : n < m
  · exact he n hn
  · have hmn : m ≤ n := by omega
    have hTn : T ^ n = 0 := by
      have hn' : n = m + (n - m) := by omega
      conv_lhs => rw [hn']
      rw [pow_add, ht, zero_mul]
    have hpt : powerRank T n = 0 := by
      simp [powerRank, hTn]
    have hpu : powerRank U n = 0 := by
      have hUn := h n
      rw [hpt] at hUn
      omega
    have rt := rank_step T n
    have ru := rank_step U n
    rw [hpt] at rt
    rw [hpu] at ru
    omega

theorem chain_pair_square_bound (m : ℕ) (a b : ℕ → ℕ) :
    2 * (∑ i ∈ Finset.range m, a i * b i) ≤ (∑ i ∈ Finset.range m, (a i)^2) + ∑ i ∈ Finset.range
      m, (b i)^2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro i hi
  have h' : 2 * ((a i : ℤ) * (b i : ℤ)) ≤ (a i : ℤ) ^ 2 + (b i : ℤ) ^ 2 := by
    nlinarith [sq_nonneg ((a i : ℤ) - (b i : ℤ))]
  exact_mod_cast h'

theorem chain_pair_square_rigid (m : ℕ) (a b : ℕ → ℕ) (h : (∑ i ∈ Finset.range m, (a i)^2) + (∑ i
    ∈ Finset.range m, (b i)^2) ≤ 2 * (∑ i ∈ Finset.range m, a i * b i)) :
    ∀ i < m, a i = b i := by
  intro i hi
  have hle : ∀ x y : ℕ, 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
    intro x y
    exact_mod_cast (show (2 : ℤ) * ((x : ℤ) * (y : ℤ)) ≤ (x : ℤ) ^ 2 + (y : ℤ) ^ 2 from by
      linarith [sq_nonneg ((x : ℤ) - (y : ℤ))])
  have hlt_of_ne : ∀ x y : ℕ, x ≠ y → 2 * (x * y) < x ^ 2 + y ^ 2 := by
    intro x y hxy
    have hxy' : (x : ℤ) ≠ (y : ℤ) := by exact_mod_cast hxy
    have hz : (2 : ℤ) * ((x : ℤ) * (y : ℤ)) < (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by
      rcases lt_or_gt_of_ne hxy' with hlt | hgt
      · have hd : (0 : ℤ) ≤ (y : ℤ) - (x : ℤ) - 1 := by omega
        have hmul : (0 : ℤ) ≤ ((y : ℤ) - (x : ℤ) - 1) * ((y : ℤ) - (x : ℤ)) := mul_nonneg hd (by omega)
        linarith
      · have hd : (0 : ℤ) ≤ (x : ℤ) - (y : ℤ) - 1 := by omega
        have hmul : (0 : ℤ) ≤ ((x : ℤ) - (y : ℤ) - 1) * ((x : ℤ) - (y : ℤ)) := mul_nonneg hd (by omega)
        linarith
    exact_mod_cast hz
  rw [Finset.mul_sum, ← Finset.sum_add_distrib] at h
  by_contra hne
  have hsum_lt : (∑ j ∈ Finset.range m, 2 * (a j * b j)) < ∑ j ∈ Finset.range m, (a j ^ 2 + b j ^ 2) := by
    apply Finset.sum_lt_sum
    · intro j hj
      exact hle (a j) (b j)
    · exact ⟨i, Finset.mem_range.mpr hi, hlt_of_ne (a i) (b i) hne⟩
  exact (not_lt.mpr h) hsum_lt

theorem chain_order_profile_strict {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T U : Module.End ℂ V} (h : ∀ i, powerRank U i ≤ powerRank T i) (hne : ¬ ∀ i, powerRank T i
    = powerRank U i) :
    ∃ i, finrank ℂ (ker (T^i)) < finrank ℂ (ker (U^i)) := by
  obtain ⟨i, hi⟩ := not_forall.mp hne
  have hui := h i
  have hr : powerRank U i < powerRank T i := by omega
  have hT := LinearMap.finrank_range_add_finrank_ker (T ^ i)
  have hU := LinearMap.finrank_range_add_finrank_ker (U ^ i)
  refine ⟨i, ?_⟩
  unfold powerRank at hr
  omega

end BMSZ.Counting.Analytic
