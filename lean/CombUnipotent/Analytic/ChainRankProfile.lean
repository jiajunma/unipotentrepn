import CombUnipotent.Analytic.ChainMinimum
import CombUnipotent.Analytic.ChainColumnSums
import CombUnipotent.Orbit.JordanSimilarity

/-! # Recognition of a cyclic nilpotent by power ranks -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Orbit BMSZ.Orbit.Jordan Module LinearMap

theorem chain_rank_upper {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T :
    Module.End ℂ V} (hn : IsNilpotent T) (i : ℕ) :
    powerRank T i ≤ finrank ℂ V - i := by
  rcases chain_column_rank_bound hn i with h | h
  · omega
  · change finrank ℂ (LinearMap.range (T ^ i)) ≤ finrank ℂ V - i
    rw [h, LinearMap.range_zero, finrank_bot]
    exact Nat.zero_le _

theorem chain_vanish_at_dimension {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T : Module.End ℂ V} (hn : IsNilpotent T) :
    T ^ finrank ℂ V = 0 := by
  rcases chain_column_rank_bound hn (finrank ℂ V) with h | h
  · apply LinearMap.range_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    change powerRank T (finrank ℂ V) = 0
    omega
  · exact h

theorem chain_kernel_profile {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T
    : Module.End ℂ V} (hn : IsNilpotent T) (hk : finrank ℂ (ker T) ≤ 1) (i : ℕ) :
    finrank ℂ (ker (T ^ i)) = min i (finrank ℂ V) := by
  have h := LinearMap.finrank_range_add_finrank_ker (T ^ i)
  change powerRank T i + finrank ℂ (ker (T ^ i)) = finrank ℂ V at h
  rw [chain_maximal_rank hn hk i] at h
  omega

theorem chain_column_profile {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T
    : Module.End ℂ V} (hn : IsNilpotent T) (hk : finrank ℂ (ker T) ≤ 1) (i : ℕ) :
    column T i = if i < finrank ℂ V then 1 else 0 := by
  have h := rank_step T i
  rw [chain_maximal_rank hn hk i, chain_maximal_rank hn hk (i + 1)] at h
  split <;> omega

theorem chain_principal_similarity {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T : Module.End ℂ V} (hn : IsNilpotent T) (hk : finrank ℂ (ker T) ≤ 1) {W : Type*}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {U : Module.End ℂ W} (hu : IsNilpotent
    U) (hu1 : finrank ℂ (ker U) ≤ 1) (he : finrank ℂ V = finrank ℂ W) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ x, U (e x) = e (T x) := by
  apply Jordan.similar_of_ranks hn hu
  intro k
  rw [chain_maximal_rank hn hk k, chain_maximal_rank hu hu1 k, he]

theorem chain_principal_row_count {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T : Module.End ℂ V} (hn : IsNilpotent T) (hk : finrank ℂ (ker T) ≤ 1) {H : ℕ → Submodule ℂ
    V} (hh : ∀ i, Head T i (H i)) (i : ℕ) :
    finrank ℂ (H i) = if i + 1 = finrank ℂ V then 1 else 0 := by
  have h0 := rank_step T i
  have h1 := rank_step T (i + 1)
  rw [chain_maximal_rank hn hk i, chain_maximal_rank hn hk (i + 1)] at h0
  rw [chain_maximal_rank hn hk (i + 1), chain_maximal_rank hn hk (i + 1 + 1)] at h1
  have hd := Jordan.Head.dim (hh i)
  split_ifs with h <;> omega

theorem chain_principal_complement {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T : Module.End ℂ V} (hn : IsNilpotent T) (hk : finrank ℂ (ker T) ≤ 1) (i : ℕ) (hi : i ≤
    finrank ℂ V) :
    LinearMap.range (T^i) = ker (T ^ (finrank ℂ V - i)) := by
  have hpow : T ^ finrank ℂ V = 0 := by
    have hr : powerRank T (finrank ℂ V) = 0 := by
      simpa using chain_maximal_rank hn hk (finrank ℂ V)
    have hrange : LinearMap.range (T ^ finrank ℂ V) = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      exact hr
    exact LinearMap.range_eq_bot.mp hrange
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx
    rcases hx with ⟨y, rfl⟩
    change (T ^ (finrank ℂ V - i) * T ^ i) y = 0
    rw [← pow_add, Nat.sub_add_cancel hi, hpow]
    simp
  · have hri : finrank ℂ (LinearMap.range (T ^ i)) = finrank ℂ V - i :=
      chain_maximal_rank hn hk i
    have hrd : powerRank T (finrank ℂ V - i) = i := by
      rw [chain_maximal_rank hn hk]
      exact Nat.sub_sub_self hi
    have hrd' : finrank ℂ (LinearMap.range (T ^ (finrank ℂ V - i))) = i := hrd
    have hnull := (T ^ (finrank ℂ V - i)).finrank_range_add_finrank_ker
    have hker : finrank ℂ (LinearMap.ker (T ^ (finrank ℂ V - i))) =
        finrank ℂ V - i := by
      omega
    exact hri.trans hker.symm

theorem chain_zero_profile {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T :
    Module.End ℂ V} (hn : IsNilpotent T) (h0 : powerRank T 1 = 0) :
    ∀ i, column T i = if i = 0 then finrank ℂ V else 0 := by
  have hT : T ^ 1 = 0 := by
    apply LinearMap.range_eq_bot.mp
    exact Submodule.finrank_eq_zero.mp h0
  intro i
  by_cases hi : i = 0
  · subst i
    rw [if_pos rfl]
    have hr := rank_step T 0
    rw [rank_zero T] at hr
    simpa [h0] using hr.symm
  · have h1i : 1 ≤ i := by omega
    simp [hi, chain_column_vanish hT h1i]

theorem chain_principal_kernel_criterion {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) :
    (∀ i, powerRank T i = finrank ℂ V - i) ↔ IsNilpotent T ∧ finrank ℂ (ker T) ≤ 1 := by
  constructor
  · intro h
    constructor
    · refine ⟨finrank ℂ V, ?_⟩
      apply LinearMap.range_eq_bot.mp
      apply Submodule.finrank_eq_zero.mp
      change powerRank T (finrank ℂ V) = 0
      rw [h, Nat.sub_self]
    · have h₁ := h 1
      unfold powerRank at h₁
      have he : T ^ 1 = T := pow_one T
      rw [he] at h₁
      have hr := T.finrank_range_add_finrank_ker
      omega
  · rintro ⟨hn, hk⟩ i
    exact chain_maximal_rank hn hk i

theorem chain_principal_longest {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (hn : IsNilpotent T) (hp : 0 < finrank ℂ V) :
    T ^ (finrank ℂ V - 1) ≠ 0 ↔ finrank ℂ (ker T) ≤ 1 := by
  constructor
  · intro h
    have hc : ∀ i : ℕ, i < finrank ℂ V → 1 ≤ column T i := by
      intro i hi
      by_contra! hz
      have he : T ^ i = 0 := chain_column_gap hn (by omega : column T i = 0)
      exact h (pow_eq_zero_of_le (by omega : i ≤ finrank ℂ V - 1) he)
    have hb : ∀ i : ℕ, 1 ≤ i → i ≤ finrank ℂ V →
        finrank ℂ (ker T) + (i - 1) ≤ finrank ℂ (ker (T ^ i)) := by
      intro i
      induction i with
      | zero =>
        intro hi
        omega
      | succ i ih =>
        intro hi hd
        by_cases hz : i = 0
        · subst i
          have he : T ^ 1 = T := pow_one T
          change finrank ℂ (ker T) + (1 - 1) ≤ finrank ℂ (ker (T ^ 1))
          rw [he]
          omega
        · have hi' := ih (by omega) (by omega)
          have hc' := hc i (by omega)
          rw [chain_nullity_step T i]
          omega
    have h₁ := hb (finrank ℂ V) hp le_rfl
    have h₂ := (ker (T ^ finrank ℂ V)).finrank_le
    omega
  · intro hk hz
    have hr := chain_maximal_rank hn hk (finrank ℂ V - 1)
    unfold powerRank at hr
    rw [hz, LinearMap.range_zero, finrank_bot] at hr
    omega

end BMSZ.Counting.Analytic
