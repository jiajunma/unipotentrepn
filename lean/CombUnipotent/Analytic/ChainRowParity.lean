import CombUnipotent.Analytic.ChainSignCounts

/-! # Rank tests for the parity of all occurring lengths -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Orbit BMSZ.Orbit.Jordan Module LinearMap
open scoped Classical

theorem chain_parity_sign (a b : ℕ) :
    (-1 : ℂ)^a = (-1 : ℂ)^b ↔ a % 2 = b % 2 := by
  have ha : (-1 : ℂ) ^ a = (-1 : ℂ) ^ (a % 2) :=
    neg_one_pow_eq_pow_mod_two (R := ℂ) a
  have hb : (-1 : ℂ) ^ b = (-1 : ℂ) ^ (b % 2) :=
    neg_one_pow_eq_pow_mod_two (R := ℂ) b
  constructor
  · intro h
    have h' : (-1 : ℂ) ^ (a % 2) = (-1 : ℂ) ^ (b % 2) := by
      calc
        (-1 : ℂ) ^ (a % 2) = (-1 : ℂ) ^ a := ha.symm
        _ = (-1 : ℂ) ^ b := h
        _ = (-1 : ℂ) ^ (b % 2) := hb
    have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2
    · omega
    · norm_num [ha2, hb2] at h'
    · norm_num [ha2, hb2] at h'
    · omega
  · intro h
    calc
      (-1 : ℂ) ^ a = (-1 : ℂ) ^ (a % 2) := ha
      _ = (-1 : ℂ) ^ (b % 2) := by rw [h]
      _ = (-1 : ℂ) ^ b := hb.symm

theorem chain_uniform_parity {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T
    : Module.End ℂ V) (n : ℕ) :
    chainUniform T ((-1 : ℂ)^(n+1)) ↔ ∀ i, 0 < chainCount T i → (i+1) % 2 = n % 2 := by
  have hpow : ∀ a b : ℕ, ((-1 : ℂ) ^ a = (-1 : ℂ) ^ b) ↔ a % 2 = b % 2 := by
    intro a b
    have ha : (-1 : ℂ) ^ a = (-1 : ℂ) ^ (a % 2) :=
      neg_one_pow_eq_pow_mod_two (R := ℂ) a
    have hb : (-1 : ℂ) ^ b = (-1 : ℂ) ^ (b % 2) :=
      neg_one_pow_eq_pow_mod_two (R := ℂ) b
    calc
      ((-1 : ℂ) ^ a = (-1 : ℂ) ^ b) ↔
          ((-1 : ℂ) ^ (a % 2) = (-1 : ℂ) ^ (b % 2)) := by
            rw [ha, hb]
      _ ↔ a % 2 = b % 2 := by
        have ha' : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb' : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;>
          norm_num [ha', hb']
  unfold chainUniform
  constructor
  · intro h i hi
    have hp : i % 2 = (n + 1) % 2 := (hpow i (n + 1)).mp (h i hi)
    omega
  · intro h i hi
    apply (hpow i (n + 1)).mpr
    have hp := h i hi
    omega

theorem chain_uniform_odd {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T :
    Module.End ℂ V) :
    chainUniform T 1 ↔ ∀ i, 0 < chainCount T i → Odd (i+1) := by
  have hpow : ∀ i : ℕ, (-1 : ℂ) ^ i = 1 ↔ i % 2 = 0 := by
    intro i
    constructor
    · intro h
      by_contra hne
      have hmod : i % 2 = 1 := by omega
      rw [neg_one_pow_eq_pow_mod_two (R := ℂ) i, hmod] at h
      norm_num at h
    · intro hmod
      rw [neg_one_pow_eq_pow_mod_two (R := ℂ) i, hmod]
      simp
  unfold chainUniform
  constructor
  · intro h i hi
    rw [Nat.odd_iff]
    have he : (-1 : ℂ) ^ i = 1 := h i hi
    have hm : i % 2 = 0 := (hpow i).mp he
    omega
  · intro h i hi
    apply (hpow i).mpr
    have ho : (i + 1) % 2 = 1 := by
      rw [← Nat.odd_iff]
      exact h i hi
    omega

theorem chain_uniform_even {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T :
    Module.End ℂ V) :
    chainUniform T (-1) ↔ ∀ i, 0 < chainCount T i → Even (i+1) := by
  unfold chainUniform
  constructor
  · intro h i hi
    have ho : Odd i :=
      (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).mp (h i hi)
    rw [Nat.odd_iff] at ho
    rw [Nat.even_iff]
    omega
  · intro h i hi
    apply (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).mpr
    have he := h i hi
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff]
    omega

theorem chain_uniform_common {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T
    : Module.End ℂ V) :
    (chainUniform T 1 ∨ chainUniform T (-1)) ↔ ∀ i, 0 < chainCount T i → ∀ j, 0 < chainCount T j
      → (-1 : ℂ)^i = (-1 : ℂ)^j := by
  classical
  constructor
  · intro h i hi j hj
    rcases h with h | h
    · exact (h i hi).trans (h j hj).symm
    · exact (h i hi).trans (h j hj).symm
  · intro h
    by_cases hex : ∃ i, 0 < chainCount T i
    · obtain ⟨i, hi⟩ := hex
      rcases neg_one_pow_eq_or ℂ i with hsign | hsign
      · left
        intro j hj
        exact (h j hj i hi).trans hsign
      · right
        intro j hj
        exact (h j hj i hi).trans hsign
    · left
      intro i hi
      exact (hex ⟨i, hi⟩).elim

theorem chain_uniform_spectral {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (hn : IsNilpotent T) (s : ℂ) :
    chainUniform T s ↔ ∀ i < finrank ℂ V, 0 < chainCount T i → (-1 : ℂ)^i = s := by
  constructor
  · intro h i hil hi
    exact h i hi
  · intro h i hi
    by_cases hil : i < finrank ℂ V
    · exact h i hil hi
    · have hvan : chainCount T i = 0 :=
        chain_count_vanish (chain_vanish_at_dimension hn) (Nat.le_of_not_gt hil)
      omega

theorem chain_uniform_rank_test {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (s : ℂ) :
    chainUniform T s ↔ ∀ i, 2 * powerRank T (i+1) < powerRank T i + powerRank T (i+2) → (-1 :
      ℂ)^i = s := by
  unfold chainUniform
  simp only [chain_count_positive]

theorem chain_uniform_full_size {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (hn : IsNilpotent T) (s : ℂ) (hu : chainUniform T s) :
    chainSignSize T s = finrank ℂ V := by
  refine Eq.trans ?_ (chain_count_weighted hn)
  unfold chainSignSize
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : chainCount T i = 0
  · simp [h]
  · have hpos : 0 < chainCount T i := Nat.pos_of_ne_zero h
    simp [hu i hpos]

theorem chain_uniform_other_size {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (hn : IsNilpotent T) (s : ℂ) (hu : chainUniform T s) {z : ℂ} (hz : z ≠ s)
    :
    chainSignSize T z = 0 := by
  classical
  unfold chainSignSize
  apply Finset.sum_eq_zero
  intro i _
  by_cases hc : chainCount T i = 0
  · simp [hc]
  · rw [hu i (Nat.pos_of_ne_zero hc)]
    simp [Ne.symm hz]

theorem chain_uniform_character {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (hn : IsNilpotent T) (s : ℂ) (hp : 0 < finrank ℂ V) (hu : chainUniform T
    s) :
    s = 1 ∨ s = -1 := by
  classical
  by_cases h : ∃ i, 0 < chainCount T i
  · obtain ⟨i, hi⟩ := h
    rw [← hu i hi]
    exact neg_one_pow_eq_or ℂ i
  · exfalso
    have hzero : ∀ i, chainCount T i = 0 := by
      intro i
      have hni : ¬ 0 < chainCount T i := fun hpi => h ⟨i, hpi⟩
      omega
    have hsum := chain_count_weighted (T := T) hn
    simp only [hzero, mul_zero, Finset.sum_const_zero] at hsum
    omega

end BMSZ.Counting.Analytic
