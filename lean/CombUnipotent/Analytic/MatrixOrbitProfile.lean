import CombUnipotent.Analytic.MatrixNilpotentProfile
import CombUnipotent.Analytic.MatrixChainSimilarity
import CombUnipotent.Analytic.MatrixChainBridge
import CombUnipotent.Analytic.ChainLoci
import CombUnipotent.Analytic.ChainRankProfile
import CombUnipotent.Analytic.UnitData

/-! # Classifying the full matrix orbits by power ranks -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_orbit_linear {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℂ} :
    Y ∈ adjointOrbit (unitData (Matrix ι ι ℂ)) X ↔ Matrix.toLin' Y ∈ chainOrbit (Matrix.toLin'
      X) := by
  constructor
  · intro h
    change ∃ u : (Matrix ι ι ℂ)ˣ, unitAdj (Matrix ι ι ℂ) u X = Y at h
    rcases h with ⟨u, hu⟩
    change ∃ e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ), ∀ x, Matrix.toLin' Y (e x) = e (Matrix.toLin' X x)
    refine ⟨(Matrix.GeneralLinearGroup.toLin u).toLinearEquiv, ?_⟩
    intro x
    rw [← hu]
    exact matrix_chain_transport u X x
  · intro h
    change ∃ e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ), ∀ x, Matrix.toLin' Y (e x) = e (Matrix.toLin' X x) at h
    rcases h with ⟨e, he⟩
    rcases matrix_chain_realize_similarity e X Y he with ⟨u, hu⟩
    change ∃ u : (Matrix ι ι ℂ)ˣ, unitAdj (Matrix ι ι ℂ) u X = Y
    exact ⟨u, hu.symm⟩

theorem matrix_orbit_power_ranks {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℂ} (hy
    : Y ∈ adjointOrbit (unitData (Matrix ι ι ℂ)) X) (k : ℕ) :
    matrixPowerRank Y k = matrixPowerRank X k := by
  change ∃ u : (Matrix ι ι ℂ)ˣ, unitAdj (Matrix ι ι ℂ) u X = Y at hy
  obtain ⟨u, hu⟩ := hy
  rw [← hu]
  exact matrix_chain_similarity_rank u X k

theorem matrix_orbit_kernel {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℂ} (hy : Y ∈
    adjointOrbit (unitData (Matrix ι ι ℂ)) X) :
    finrank ℂ (ker (Matrix.toLin' Y)) = finrank ℂ (ker (Matrix.toLin' X)) := by
  change ∃ u : (Matrix ι ι ℂ)ˣ, unitAdj (Matrix ι ι ℂ) u X = Y at hy
  obtain ⟨u, hu⟩ := hy
  rw [← hu]
  exact matrix_chain_kernel_conjugacy u X

theorem matrix_orbit_nilpotent {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℂ} (hy :
    Y ∈ adjointOrbit (unitData (Matrix ι ι ℂ)) X) :
    IsNilpotent Y ↔ IsNilpotent X := by
  rw [← matrix_chain_nilpotent_iff Y, ← matrix_chain_nilpotent_iff X]
  change ∃ u : (Matrix ι ι ℂ)ˣ, unitAdj (Matrix ι ι ℂ) u X = Y at hy
  obtain ⟨u, hu⟩ := hy
  have hr : ∀ k, powerRank (Matrix.toLin' Y) k = powerRank (Matrix.toLin' X) k := by
    intro k
    rw [← hu]
    exact matrix_chain_similarity_rank u X k
  have hpow (T : Module.End ℂ (ι → ℂ)) (k : ℕ) :
      T ^ k = 0 ↔ powerRank T k = 0 := by
    change T ^ k = 0 ↔ finrank ℂ (LinearMap.range (T ^ k)) = 0
    rw [← LinearMap.range_eq_bot, ← Submodule.finrank_eq_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, (hpow (Matrix.toLin' X) n).2 ?_⟩
    rw [← hr n]
    exact (hpow (Matrix.toLin' Y) n).1 hn
  · rintro ⟨n, hn⟩
    refine ⟨n, (hpow (Matrix.toLin' Y) n).2 ?_⟩
    rw [hr n]
    exact (hpow (Matrix.toLin' X) n).1 hn

theorem matrix_orbit_full_profile {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℂ} (hx
    : IsNilpotent X) (hk : finrank ℂ (ker (Matrix.toLin' X)) ≤ 1) (hy : IsNilpotent Y) (hl :
    finrank ℂ (ker (Matrix.toLin' Y)) ≤ 1) :
    Y ∈ adjointOrbit (unitData (Matrix ι ι ℂ)) X := by
  have hx' : IsNilpotent (Matrix.toLin' X) := (matrix_chain_nilpotent_iff X).mpr hx
  have hy' : IsNilpotent (Matrix.toLin' Y) := (matrix_chain_nilpotent_iff Y).mpr hy
  obtain ⟨e, he⟩ := chain_principal_similarity (T := Matrix.toLin' X) (U := Matrix.toLin' Y) hx' hk hy' hl rfl
  obtain ⟨u, hu⟩ := matrix_chain_realize_similarity e X Y he
  change ∃ u : (Matrix ι ι ℂ)ˣ, unitAdj (Matrix ι ι ℂ) u X = Y
  exact ⟨u, hu.symm⟩

theorem matrix_orbit_intertwiner {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℂ} :
    Y ∈ adjointOrbit (unitData (Matrix ι ι ℂ)) X ↔ ∃ u : (Matrix ι ι ℂ)ˣ, u.val * X = Y * u.val
      := by
  change (∃ u : (Matrix ι ι ℂ)ˣ, unitAdj (Matrix ι ι ℂ) u X = Y) ↔
    ∃ u : (Matrix ι ι ℂ)ˣ, u.val * X = Y * u.val
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    exact (matrix_chain_action_iff X Y u).mp hu.symm
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    exact ((matrix_chain_action_iff X Y u).mpr hu).symm

end BMSZ.Counting.Analytic
