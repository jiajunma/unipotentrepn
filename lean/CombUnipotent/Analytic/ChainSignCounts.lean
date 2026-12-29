import CombUnipotent.Analytic.ChainSigns
import CombUnipotent.Analytic.ChainRankProfile
import CombUnipotent.Analytic.ChainHeadDimension
import CombUnipotent.Analytic.ChainOrder

/-! # Counting string lengths and the two parity dimensions -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Orbit BMSZ.Orbit.Jordan Module LinearMap
open scoped Classical

theorem chain_count_head {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T :
    Module.End ℂ V} {H : ℕ → Submodule ℂ V} (hh : ∀ i, Head T i (H i)) (i : ℕ) :
    chainCount T i = finrank ℂ (H i) := by
  unfold chainCount
  have h := (hh i).dim
  omega

theorem chain_count_rank_formula {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (i : ℕ) :
    chainCount T i = powerRank T i + powerRank T (i+2) - 2 * powerRank T (i+1) := by
  have h₁ := rank_step T i
  have h₂ := rank_step T (i + 1)
  have hindex : i + 1 + 1 = i + 2 := by omega
  rw [hindex] at h₂
  unfold chainCount
  omega

theorem chain_count_positive {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T
    : Module.End ℂ V) (i : ℕ) :
    0 < chainCount T i ↔ 2 * powerRank T (i+1) < powerRank T i + powerRank T (i+2) := by
  unfold chainCount
  have h₁ := rank_step T i
  have h₂ := rank_step T (i + 1)
  have hindex : i + 1 + 1 = i + 2 := by omega
  rw [hindex] at h₂
  omega

theorem chain_count_vanish {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T :
    Module.End ℂ V} {m : ℕ} (ht : T ^ m = 0) {i : ℕ} (hi : m ≤ i) :
    chainCount T i = 0 := by
  have hTi : T ^ i = 0 := pow_eq_zero_of_le hi ht
  have hcol : column T i = 0 := by
    simp [column, hTi]
  simp [chainCount, hcol]

theorem chain_count_weighted {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T
    : Module.End ℂ V} (hn : IsNilpotent T) :
    (∑ i ∈ Finset.range (finrank ℂ V), (i+1) * chainCount T i) = finrank ℂ V := by
  choose H hh using fun i => Jordan.exists_head T i
  have hcount : ∀ i, chainCount T i = finrank ℂ (H i) := by
    intro i
    unfold chainCount
    have hdim := Jordan.Head.dim (hh i)
    omega
  simp_rw [hcount]
  exact Jordan.dimension hh (chain_vanish_at_dimension hn)

theorem chain_count_total {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T :
    Module.End ℂ V} (hn : IsNilpotent T) :
    (∑ i ∈ Finset.range (finrank ℂ V), chainCount T i) = finrank ℂ (ker T) := by
  classical
  choose H hh using (fun i => Jordan.exists_head T i)
  have hcount : ∀ i, chainCount T i = finrank ℂ (H i) := by
    intro i
    unfold chainCount
    have hdim := (hh i).dim
    omega
  calc
    (∑ i ∈ Finset.range (finrank ℂ V), chainCount T i)
        = ∑ i ∈ Finset.range (finrank ℂ V), finrank ℂ (H i) :=
          Finset.sum_congr rfl fun i _ => hcount i
    _ = finrank ℂ (ker T) :=
          chain_head_total (chain_vanish_at_dimension hn) hh

theorem chain_count_intrinsic {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T
    U : Module.End ℂ V} (hr : ∀ i, powerRank T i = powerRank U i) (i : ℕ) :
    chainCount T i = chainCount U i := by
  unfold chainCount
  rw [chain_order_column_recovery hr i, chain_order_column_recovery hr (i + 1)]

theorem chain_uniform_heads {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T :
    Module.End ℂ V} {H : ℕ → Submodule ℂ V} (hh : ∀ i, Head T i (H i)) (s : ℂ) :
    chainUniform T s ↔ ∀ i, H i ≠ ⊥ → (-1 : ℂ)^i = s := by
  have hc : ∀ i, chainCount T i = finrank ℂ (H i) := by
    intro i
    have hd := (hh i).dim
    unfold chainCount
    omega
  simpa [chainUniform, hc, Nat.pos_iff_ne_zero, Submodule.finrank_eq_zero]

theorem chain_sign_size_intrinsic {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T U : Module.End ℂ V} (hr : ∀ i, powerRank T i = powerRank U i) (s : ℂ) :
    chainSignSize T s = chainSignSize U s := by
  unfold chainSignSize chainCount
  simp_rw [chain_order_column_recovery hr]

theorem chain_sign_size_total {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T
    : Module.End ℂ V} (hn : IsNilpotent T) :
    chainSignSize T 1 + chainSignSize T (-1) = finrank ℂ V := by
  choose H hh using fun i => Jordan.exists_head T i
  have hdim := Jordan.dimension hh (chain_vanish_at_dimension hn)
  unfold chainSignSize
  rw [← Finset.sum_add_distrib]
  refine Eq.trans ?_ hdim
  apply Finset.sum_congr rfl
  intro i hi
  have hc : chainCount T i = finrank ℂ (H i) := by
    unfold chainCount
    have hd := (hh i).dim
    omega
  rcases neg_one_pow_eq_or ℂ i with h | h
  · have hne : (-1 : ℂ) ^ i ≠ -1 := by
      rw [h]
      norm_num
    rw [if_pos h, if_neg hne, hc, add_zero]
  · have hne : (-1 : ℂ) ^ i ≠ 1 := by
      rw [h]
      norm_num
    rw [if_neg hne, if_pos h, hc, zero_add]

end BMSZ.Counting.Analytic
