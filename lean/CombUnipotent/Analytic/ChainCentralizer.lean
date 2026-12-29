import CombUnipotent.Analytic.ChainHomDimension
import CombUnipotent.Analytic.ChainRigidity

/-! # The sharp lower bound for a nilpotent centralizer -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting

theorem chain_centralizer_minimum {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T : Module.End ℂ V} (hn : IsNilpotent T) :
    finrank ℂ V ≤ finrank ℂ (ker (Neutral.difference T T)) ∧ (finrank ℂ (ker (Neutral.difference
      T T)) = finrank ℂ V ↔ ∀ i, column T i ≤ 1) := by
  have ht : T ^ finrank ℂ V = 0 := chain_vanish_at_dimension hn
  rw [chain_centralizer_square ht]
  have hcol := chain_column_dimension ht
  constructor
  · have hmono := chain_square_sum_mono T (finrank ℂ V)
    rw [hcol] at hmono
    exact hmono
  · constructor
    · intro h
      apply (chain_square_eq_linear ht).mp
      exact h.trans hcol.symm
    · intro h
      exact ((chain_square_eq_linear ht).mpr h).trans hcol

theorem chain_centralizer_kernel {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (hn : IsNilpotent T) :
    finrank ℂ (ker (Neutral.difference T T)) = finrank ℂ V ↔ finrank ℂ (ker T) ≤ 1 := by
  have ht : T ^ finrank ℂ V = 0 := chain_vanish_at_dimension hn
  rw [chain_centralizer_square ht]
  constructor
  · intro h
    apply (chain_column_width (T := T)).mp
    apply (chain_square_eq_linear ht).mp
    rw [chain_column_dimension ht]
    exact h
  · intro h
    have hs := (chain_square_eq_linear ht).mpr ((chain_column_width (T := T)).mpr h)
    rw [chain_column_dimension ht] at hs
    exact hs

theorem chain_centralizer_height {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (hn : IsNilpotent T) (hp : 0 < finrank ℂ V) :
    finrank ℂ (ker (Neutral.difference T T)) = finrank ℂ V ↔ T ^ (finrank ℂ V - 1) ≠ 0 := by
  have ht : T ^ finrank ℂ V = 0 := chain_vanish_at_dimension hn
  have hcol : (∑ i ∈ Finset.range (finrank ℂ V), column T i) = finrank ℂ V :=
    chain_column_dimension ht
  rw [chain_centralizer_square ht]
  constructor
  · intro h
    exact (chain_principal_longest hn hp).mpr
      ((chain_column_width (T := T)).mp
        ((chain_square_eq_linear ht).mp (h.trans hcol.symm)))
  · intro h
    have hker : finrank ℂ (ker T) ≤ 1 := (chain_principal_longest hn hp).mp h
    have hwidth : ∀ i, column T i ≤ 1 := (chain_column_width (T := T)).mpr hker
    exact ((chain_square_eq_linear ht).mpr hwidth).trans hcol

theorem chain_centralizer_upper {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (hn : IsNilpotent T) :
    finrank ℂ (ker (Neutral.difference T T)) ≤ finrank ℂ V * finrank ℂ (ker T) := by
  exact chain_intertwiner_cap (chain_vanish_at_dimension hn) T

theorem chain_centralizer_parity {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (hn : IsNilpotent T) :
    finrank ℂ (ker (Neutral.difference T T)) % 2 = finrank ℂ V % 2 := by
  have ht := chain_vanish_at_dimension hn
  rw [chain_centralizer_square ht, chain_square_parity T (finrank ℂ V), chain_column_dimension ht]

theorem chain_centralizer_gap {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T
    : Module.End ℂ V} (hn : IsNilpotent T) (hk : 1 < finrank ℂ (ker T)) :
    finrank ℂ V + 2 ≤ finrank ℂ (ker (Neutral.difference T T)) := by
  have ht : T ^ finrank ℂ V = 0 := chain_vanish_at_dimension hn
  have he := chain_square_eq_linear ht
  have hcol := chain_column_dimension ht
  have hnot : ¬ (∀ i, column T i ≤ 1) := by
    intro h
    have hle : finrank ℂ (ker T) ≤ 1 := (chain_column_width (T := T)).mp h
    omega
  have hne : (∑ i ∈ Finset.range (finrank ℂ V), column T i ^ 2) ≠
      (∑ i ∈ Finset.range (finrank ℂ V), column T i) := by
    intro h
    exact hnot (he.mp h)
  obtain ⟨k, hk⟩ := chain_square_linear_gap T (finrank ℂ V)
  rw [chain_centralizer_square ht]
  omega

theorem chain_tangent_dimension {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (hn : IsNilpotent T) :
    finrank ℂ (LinearMap.range (Neutral.difference T T)) + finrank ℂ (ker (Neutral.difference T
      T)) = (finrank ℂ V) ^ 2 := by
  rw [(Neutral.difference T T).finrank_range_add_finrank_ker, Module.finrank_linearMap, pow_two]

theorem chain_tangent_even {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T :
    Module.End ℂ V} (hn : IsNilpotent T) :
    Even (finrank ℂ (LinearMap.range (Neutral.difference T T))) := by
  classical
  have ht := chain_vanish_at_dimension hn
  have hdim := (Neutral.difference T T).finrank_range_add_finrank_ker
  rw [Module.finrank_linearMap, chain_centralizer_square ht] at hdim
  have hp := chain_square_parity T (finrank ℂ V)
  rw [chain_column_dimension ht] at hp
  have hs : (finrank ℂ V * finrank ℂ V) % 2 = finrank ℂ V % 2 := by
    rw [Nat.mul_mod]
    have hlt : finrank ℂ V % 2 < 2 := Nat.mod_lt _ (by decide)
    have hmod : finrank ℂ V % 2 = 0 ∨ finrank ℂ V % 2 = 1 := by
      omega
    rcases hmod with h | h <;> simp [h]
  rw [Nat.even_iff]
  omega

end BMSZ.Counting.Analytic
