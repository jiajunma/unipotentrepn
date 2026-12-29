import CombUnipotent.Orbit.JordanDimension

/-! # Equality and strict inequalities for column square sums -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

theorem chain_column_vanish {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T :
    Module.End ℂ V} {k : ℕ} (hk : T ^ k = 0) {i : ℕ} (hi : k ≤ i) :
    column T i = 0 := by
  unfold column
  rw [pow_eq_zero_of_le hi hk, LinearMap.range_zero, inf_bot_eq, finrank_bot]

theorem chain_column_width {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T :
    Module.End ℂ V} :
    (∀ i, column T i ≤ 1) ↔ finrank ℂ (ker T) ≤ 1 := by
  constructor
  · intro h
    have h0 := h 0
    rw [column, pow_zero] at h0
    change finrank ℂ (LinearMap.ker T ⊓ LinearMap.range (LinearMap.id : Module.End ℂ V) : Submodule ℂ V) ≤ 1 at h0
    rw [LinearMap.range_id, inf_top_eq] at h0
    exact h0
  · intro h i
    rw [column]
    exact le_trans (Submodule.finrank_mono inf_le_left) h

theorem chain_column_gap {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T :
    Module.End ℂ V} (hn : IsNilpotent T) {i : ℕ} (hi : column T i = 0) :
    T ^ i = 0 := by
  obtain ⟨m, hm⟩ := hn
  have hcol : ∀ k : ℕ, column T (i + k) = 0 := by
    intro k
    have hle := column_antitone T (Nat.le_add_right i k)
    rw [hi] at hle
    exact le_antisymm hle (Nat.zero_le _)
  have hrank : ∀ k : ℕ, powerRank T i = powerRank T (i + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        powerRank T i = powerRank T (i + k) := ih
        _ = column T (i + k) + powerRank T (i + k + 1) := rank_step T (i + k)
        _ = powerRank T (i + (k + 1)) := by
          rw [hcol k, zero_add, Nat.add_assoc]
  have hpow : T ^ (i + m) = 0 := by
    rw [pow_add, hm, mul_zero]
  have hzero : powerRank T i = 0 := by
    rw [hrank m]
    simp [powerRank, hpow]
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hzero)

theorem chain_rank_strict {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T :
    Module.End ℂ V} (hn : IsNilpotent T) {i : ℕ} (hi : T ^ i ≠ 0) :
    powerRank T (i+1) < powerRank T i := by
  by_contra h
  have hstep := rank_step T i
  have hcol : column T i = 0 := by omega
  obtain ⟨m, hm⟩ := hn
  have hrank : ∀ k : ℕ, powerRank T (i + k) = powerRank T i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hcol' : column T (i + k) = 0 := by
        have hle : column T (i + k) ≤ column T i :=
          column_antitone T (show i ≤ i + k by omega)
        omega
      have hst := rank_step T (i + k)
      have hind : i + (k + 1) = (i + k) + 1 := by omega
      rw [hind]
      omega
  have hpow : T ^ (i + m) = 0 := by
    rw [pow_add, hm, mul_zero]
  have hpr0 : powerRank T (i + m) = 0 := by
    apply Submodule.finrank_eq_zero.mpr
    exact LinearMap.range_eq_bot.mpr hpow
  have hpri : powerRank T i = 0 := by
    rw [← hrank m]
    exact hpr0
  exact hi (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hpri))

theorem chain_square_eq_linear {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} {m : ℕ} (ht : T ^ m = 0) :
    (∑ i ∈ Finset.range m, column T i ^ 2) = (∑ i ∈ Finset.range m, column T i) ↔ ∀ i, column T
      i ≤ 1 := by
  have hpr : powerRank T m = 0 := by
    simp [powerRank, ht]
  have hcm : column T m = 0 := by
    have hs := rank_step T m
    rw [hpr] at hs
    omega
  have hzero : ∀ i, m ≤ i → column T i = 0 := by
    intro i hi
    have hanti := column_antitone T hi
    omega
  have hle : ∀ c : ℕ, c ≤ c ^ 2 := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · have hc1 : 1 ≤ c := by omega
      have hmul := Nat.mul_le_mul hc1 (Nat.le_refl c)
      simpa [pow_two] using hmul
  constructor
  · intro hsum i
    by_contra hnot
    have hgt : 1 < column T i := by omega
    have him : i < m := by
      by_contra hni
      have hmi : m ≤ i := by omega
      have hz := hzero i hmi
      omega
    have hi_mem : i ∈ Finset.range m := Finset.mem_range.mpr him
    have hstrict : column T i < column T i ^ 2 := by
      have h2 : 2 ≤ column T i := by omega
      have hmul := Nat.mul_le_mul h2 (Nat.le_refl (column T i))
      rw [pow_two]
      omega
    have hlt : (∑ j ∈ Finset.range m, column T j) <
        (∑ j ∈ Finset.range m, column T j ^ 2) := by
      apply Finset.sum_lt_sum
      · intro j hj
        exact hle _
      · exact ⟨i, hi_mem, hstrict⟩
    omega
  · intro h
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hc0 : column T i = 0
    · simp [hc0]
    · have hc1 : column T i = 1 := by
        have hci := h i
        omega
      simp [hc1]

theorem chain_column_rank_bound {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (hn : IsNilpotent T) (i : ℕ) :
    powerRank T i + i ≤ finrank ℂ V ∨ T ^ i = 0 := by
  obtain ⟨m, hm⟩ := hn
  induction i with
  | zero =>
      left
      simpa [BMSZ.Orbit.rank_zero]
  | succ i ih =>
      by_cases hTi : T ^ i = 0
      · right
        rw [pow_succ, hTi, zero_mul]
      · have hpi : powerRank T i + i ≤ finrank ℂ V := ih.resolve_right hTi
        by_cases hc : 0 < column T i
        · left
          have hr := rank_step T i
          omega
        · exfalso
          have hc0 : column T i = 0 := by omega
          have hcol : ∀ k : ℕ, column T (i + k) = 0 := by
            intro k
            have hle := (column_antitone T) (show i ≤ i + k by omega)
            omega
          have hprank : ∀ k : ℕ, powerRank T (i + k) = powerRank T i := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
                have heq : i + (k + 1) = (i + k) + 1 := by omega
                rw [heq]
                have hr := rank_step T (i + k)
                rw [hcol k, zero_add] at hr
                rw [← hr]
                exact ihk
          have hzm : T ^ (i + m) = 0 := by
            rw [pow_add, hm, mul_zero]
          have hpr0 : powerRank T (i + m) = 0 := by
            apply Submodule.finrank_eq_zero.mpr
            exact LinearMap.range_eq_bot.mpr hzm
          have hpi0 : powerRank T i = 0 := (hprank m).symm.trans hpr0
          exact hTi (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hpi0))

theorem chain_maximal_rank {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T :
    Module.End ℂ V} (hn : IsNilpotent T) (hk : finrank ℂ (ker T) ≤ 1) (i : ℕ) :
    powerRank T i = finrank ℂ V - i := by
  induction i with
  | zero =>
      simpa using BMSZ.Orbit.rank_zero T
  | succ i ih =>
      change powerRank T (i + 1) = finrank ℂ V - (i + 1)
      by_cases hcol0 : column T i = 0
      · have hconst : ∀ k : ℕ, powerRank T (i + k) = powerRank T i := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
              have hle : column T (i + k) ≤ column T i :=
                (column_antitone T) (by omega)
              have hcol : column T (i + k) = 0 := by omega
              have hs := rank_step T (i + k)
              rw [hcol, zero_add] at hs
              calc
                powerRank T (i + (k + 1)) = powerRank T (i + k + 1) := by
                  exact congrArg (powerRank T) (Nat.add_assoc i k 1).symm
                _ = powerRank T (i + k) := hs.symm
                _ = powerRank T i := ihk
        rcases hn with ⟨n, hn⟩
        have hzero : T ^ (i + n) = 0 := by
          rw [pow_add, hn, mul_zero]
        have hpow : powerRank T (i + n) = 0 := by
          change finrank ℂ (LinearMap.range (T ^ (i + n))) = 0
          exact Submodule.finrank_eq_zero.mpr (LinearMap.range_eq_bot.mpr hzero)
        have hpi : powerRank T i = 0 := by
          rw [← hconst n]
          exact hpow
        have hpi1 : powerRank T (i + 1) = 0 := by
          have hs := rank_step T i
          omega
        rw [hpi1]
        omega
      · have hcol_le : column T i ≤ finrank ℂ (ker T) :=
          Submodule.finrank_mono inf_le_left
        have hcol : column T i = 1 := by omega
        have hs := rank_step T i
        omega

theorem chain_square_sum_mono {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T
    : Module.End ℂ V) (m : ℕ) :
    (∑ i ∈ Finset.range m, column T i) ≤ ∑ i ∈ Finset.range m, column T i ^ 2 := by
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : column T i = 0
  · simp [h]
  · have hpos : 1 ≤ column T i := by omega
    simpa [pow_two] using Nat.mul_le_mul_left (column T i) hpos

end BMSZ.Counting.Analytic
