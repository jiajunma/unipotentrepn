import CombUnipotent.Analytic.MatrixChainBridge
import CombUnipotent.Analytic.ChainTriples
import CombUnipotent.Analytic.MatrixRaising
import CombUnipotent.Analytic.ChainMinimum

/-! # Nilpotence and dimension tests for matrices of arbitrary finite size -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_chain_fix_dimension {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    finrank ℂ (lieFix X) = finrank ℂ (ker (Neutral.difference (Matrix.toLin' X) (Matrix.toLin'
      X))) := by
  rw [← matrix_chain_fix_image X]
  exact ((Matrix.toLin' : Matrix ι ι ℂ ≃ₗ[ℂ] Module.End ℂ (ι → ℂ)).finrank_map_eq (lieFix X)).symm

theorem matrix_chain_triple_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (h e f : Matrix ι ι ℂ) :
    Triple (Matrix.toLin' h) (Matrix.toLin' e) (Matrix.toLin' f) ↔ Triple h e f := by
  let A := (@lieEquivMatrix' ℂ _ ι _ _).symm
  change Triple (A h) (A e) (A f) ↔ Triple h e f
  constructor
  · intro t
    have t' := chain_triple_lie_map A.symm t
    simpa only [A.symm_apply_apply] using t'
  · intro t
    exact chain_triple_lie_map A t

theorem matrix_chain_nilpotent {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι ℂ} (t :
    Triple h e f) :
    IsNilpotent e := by
  apply (matrix_chain_nilpotent_iff e).mp
  exact chain_raising_nilpotent (chain_triple_lie_map (@lieEquivMatrix' ℂ _ ι _ _).symm t)

theorem matrix_chain_lower_nilpotent {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι
    ℂ} (t : Triple h e f) :
    IsNilpotent f := by
  apply (matrix_chain_nilpotent_iff f).mp
  exact chain_lowering_nilpotent (chain_triple_lie_map (@lieEquivMatrix' ℂ _ ι _ _).symm t)

theorem matrix_chain_profile {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hn :
    IsNilpotent X) (hk : finrank ℂ (ker (Matrix.toLin' X)) ≤ 1) (k : ℕ) :
    matrixPowerRank X k = Fintype.card ι - k := by
  unfold matrixPowerRank
  rw [chain_maximal_rank ((matrix_chain_nilpotent_iff X).mpr hn) hk k]
  simp [Module.finrank_pi]

theorem matrix_chain_rank_drop {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hn :
    IsNilpotent X) {k : ℕ} (hk : X ^ k ≠ 0) :
    matrixPowerRank X (k + 1) < matrixPowerRank X k := by
  apply chain_rank_strict ((matrix_chain_nilpotent_iff X).mpr hn)
  intro hpow
  apply hk
  apply (Matrix.toLinAlgEquiv' : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ)).injective
  rw [map_pow, map_zero]
  exact hpow

theorem matrix_chain_power_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hn :
    IsNilpotent X) :
    X ^ Fintype.card ι = 0 := by
  have hn' : IsNilpotent (Matrix.toLin' X) :=
    (matrix_chain_nilpotent_iff X).mpr hn
  have hdim : finrank ℂ (ι → ℂ) = Fintype.card ι := by
    simp [finrank_pi]
  have hz : (Matrix.toLin' X) ^ Fintype.card ι = 0 := by
    rcases chain_column_rank_bound hn' (Fintype.card ι) with h | h
    · rw [hdim] at h
      have hr : powerRank (Matrix.toLin' X) (Fintype.card ι) = 0 := by
        omega
      have hr' : finrank ℂ
          (LinearMap.range ((Matrix.toLin' X) ^ Fintype.card ι)) = 0 := hr
      exact LinearMap.range_eq_bot.mp
        (Submodule.finrank_eq_zero.mp hr')
    · exact h
  apply (Matrix.toLinAlgEquiv' :
    Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ)).injective
  rw [map_pow, map_zero]
  exact hz

theorem matrix_chain_neutrals {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι ℂ} (t :
    Triple h e f) {p u v : Matrix ι ι ℂ} (s : Triple p u v) (hr : ∀ k, matrixPowerRank e k =
    matrixPowerRank u k) :
    ∃ A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ), (∀ x, Matrix.toLin' u (A x) = A (Matrix.toLin' e x)) ∧ ∀ x,
      Matrix.toLin' p (A x) = A (Matrix.toLin' h x) := by
  let L := (@lieEquivMatrix' ℂ _ ι _ _).symm
  exact chain_neutral_comparison (chain_triple_lie_map L t) (chain_triple_lie_map L s) hr

theorem matrix_chain_rank_test {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (k : ℕ)
    :
    matrixPowerRank X k = 0 ↔ X ^ k = 0 := by
  unfold matrixPowerRank BMSZ.Orbit.powerRank
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  let A : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ) := Matrix.toLinAlgEquiv'
  change A X ^ k = 0 ↔ X ^ k = 0
  rw [← map_pow, ← map_zero A, A.injective.eq_iff]

end BMSZ.Counting.Analytic
