import CombUnipotent.Analytic.MatrixChainSimilarity
import CombUnipotent.Analytic.MatrixNilpotentProfile
import CombUnipotent.Analytic.MatrixPrincipalProfile
import CombUnipotent.Analytic.ChainCompletion
import CombUnipotent.Analytic.ChainRankProfile
import CombUnipotent.Analytic.UnitData
import CombUnipotent.Analytic.Orbit

/-! # Completion on matrices and recognition of the reference orbit -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_nilpotent_iff_triple {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    IsNilpotent X ↔ ∃ h f, Triple h X f := by
  constructor
  · intro hn
    obtain ⟨p, q, hpq⟩ := nilpotent_has_triple ((matrix_chain_nilpotent_iff X).mpr hn)
    refine ⟨LinearMap.toMatrix' p, LinearMap.toMatrix' q, ?_⟩
    apply (matrix_chain_triple_iff _ _ _).mp
    simpa using hpq
  · rintro ⟨h, f, t⟩
    exact matrix_chain_nilpotent t

theorem matrix_nilpotent_represented {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ}
    (hn : IsNilpotent X) :
    ∃ h f : Matrix ι ι ℂ, Represents (unitData (Matrix ι ι ℂ)) (adjointOrbit (unitData (Matrix ι
      ι ℂ)) X) h X f := by
  obtain ⟨p, q, hpq⟩ := nilpotent_has_triple ((matrix_chain_nilpotent_iff X).mpr hn)
  refine ⟨LinearMap.toMatrix' p, LinearMap.toMatrix' q, ?_, rfl⟩
  apply (matrix_chain_triple_iff _ _ _).mp
  simpa using hpq

theorem matrix_chain_rank_ceiling {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hn :
    IsNilpotent X) (k : ℕ) :
    matrixPowerRank X k ≤ Fintype.card ι - k := by
  simpa [matrixPowerRank] using
    (chain_rank_upper ((matrix_chain_nilpotent_iff X).2 hn) k)

theorem matrix_chain_regular_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    (∀ k, matrixPowerRank X k = Fintype.card ι - k) ↔ IsNilpotent X ∧ finrank ℂ (ker
      (Matrix.toLin' X)) ≤ 1 := by
  have h := chain_principal_kernel_criterion (Matrix.toLin' X)
  have hdim : finrank ℂ (ι → ℂ) = Fintype.card ι := by
    simp [finrank_pi]
  rw [hdim] at h
  rw [matrix_chain_nilpotent_iff X] at h
  exact h

theorem matrix_chain_long_power {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hn :
    IsNilpotent X) (hp : 0 < Fintype.card ι) :
    X ^ (Fintype.card ι - 1) ≠ 0 ↔ finrank ℂ (ker (Matrix.toLin' X)) ≤ 1 := by
  have hn' : IsNilpotent (Matrix.toLin' X) :=
    (matrix_chain_nilpotent_iff X).mpr hn
  have hdim : finrank ℂ (ι → ℂ) = Fintype.card ι := by
    simp [finrank_pi]
  have hp' : 0 < finrank ℂ (ι → ℂ) := by
    rw [hdim]
    exact hp
  have hmain := chain_principal_longest hn' hp'
  rw [hdim] at hmain
  let A : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ) :=
    Matrix.toLinAlgEquiv'
  have hAX : A X = Matrix.toLin' X := rfl
  have hleft :
      X ^ (Fintype.card ι - 1) ≠ 0 ↔
        (Matrix.toLin' X) ^ (Fintype.card ι - 1) ≠ 0 := by
    constructor
    · intro h h'
      apply h
      apply A.injective
      rw [map_pow, hAX, h', map_zero]
    · intro h h'
      apply h
      rw [← hAX, ← map_pow, h', map_zero]
  exact hleft.trans hmain

theorem matrix_one_string_test {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) :
    X ∈ adjointOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixRaising n) ↔ finrank ℂ (ker
      (Matrix.toLin' X)) ≤ 1 := by
  constructor
  · intro h
    change ∃ u : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      unitAdj (Matrix (Fin n) (Fin n) ℂ) u (matrixRaising n) = X at h
    obtain ⟨u, hu⟩ := h
    rw [← hu, matrix_chain_kernel_conjugacy u (matrixRaising n),
      matrix_string_kernel n]
    exact Nat.min_le_right n 1
  · intro hk
    change ∃ u : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      unitAdj (Matrix (Fin n) (Fin n) ℂ) u (matrixRaising n) = X
    have hnx : IsNilpotent (Matrix.toLin' X) :=
      (matrix_chain_nilpotent_iff X).2 hx
    have hnr : IsNilpotent (Matrix.toLin' (matrixRaising n)) :=
      (matrix_chain_nilpotent_iff (matrixRaising n)).2
        (matrix_chain_nilpotent (matrix_string_triple n))
    have hkr : finrank ℂ (ker (Matrix.toLin' (matrixRaising n))) ≤ 1 := by
      rw [matrix_string_kernel n]
      exact Nat.min_le_right n 1
    obtain ⟨A, hA⟩ := chain_principal_similarity hnr hkr hnx hk rfl
    obtain ⟨u, hu⟩ :=
      matrix_chain_realize_similarity A (matrixRaising n) X hA
    exact ⟨u, hu.symm⟩

theorem matrix_principal_power_profile {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ adjointOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixRaising n) ↔ ∀ k,
      matrixPowerRank X k = n - k := by
  constructor
  · intro hX
    change ∃ u : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      unitAdj (Matrix (Fin n) (Fin n) ℂ) u (matrixRaising n) = X at hX
    obtain ⟨u, hu⟩ := hX
    intro k
    rw [← hu, matrix_chain_similarity_rank, matrix_string_ranks]
  · intro h
    have hXnil : IsNilpotent (Matrix.toLin' X) := by
      have hr : powerRank (Matrix.toLin' X) n = 0 := by
        change matrixPowerRank X n = 0
        rw [h n, Nat.sub_self]
      have hr' : finrank ℂ (LinearMap.range ((Matrix.toLin' X) ^ n)) = 0 := hr
      have hrange : LinearMap.range ((Matrix.toLin' X) ^ n) = ⊥ :=
        Submodule.finrank_eq_zero.mp hr'
      have hzero : (Matrix.toLin' X) ^ n = 0 := by
        apply LinearMap.ext
        intro x
        have hx : ((Matrix.toLin' X) ^ n) x ∈
            LinearMap.range ((Matrix.toLin' X) ^ n) := ⟨x, rfl⟩
        rw [hrange] at hx
        simpa using hx
      exact ⟨n, hzero⟩
    have hsnil : IsNilpotent (Matrix.toLin' (matrixRaising n)) :=
      (matrix_chain_nilpotent_iff (matrixRaising n)).2
        (matrix_chain_nilpotent (matrix_string_triple n))
    have hranks : ∀ k, powerRank (Matrix.toLin' (matrixRaising n)) k =
        powerRank (Matrix.toLin' X) k := by
      intro k
      change matrixPowerRank (matrixRaising n) k = matrixPowerRank X k
      rw [matrix_string_ranks, h k]
    obtain ⟨A, hA⟩ := Jordan.similar_of_ranks hsnil hXnil hranks
    obtain ⟨u, hu⟩ := matrix_chain_realize_similarity A (matrixRaising n) X hA
    change ∃ u : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      unitAdj (Matrix (Fin n) (Fin n) ℂ) u (matrixRaising n) = X
    exact ⟨u, hu.symm⟩

theorem matrix_neutral_pair_conjugate {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι
    ℂ} (t : Triple h e f) {p u v : Matrix ι ι ℂ} (s : Triple p u v) (hr : ∀ k, matrixPowerRank e k
    = matrixPowerRank u k) :
    ∃ g : (Matrix ι ι ℂ)ˣ, u = unitAdj (Matrix ι ι ℂ) g e ∧ p = unitAdj (Matrix ι ι ℂ) g h := by
  obtain ⟨A, hAu, hAp⟩ := matrix_chain_neutrals t s hr
  obtain ⟨g, hg⟩ := matrix_chain_change_exists A
  refine ⟨g, ?_, ?_⟩
  · apply (matrix_chain_action_iff e u g).mpr
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul, map_mul]
    apply LinearMap.ext
    intro x
    change Matrix.toLin' g.val (Matrix.toLin' e x) =
      Matrix.toLin' u (Matrix.toLin' g.val x)
    calc
      Matrix.toLin' g.val (Matrix.toLin' e x) = A (Matrix.toLin' e x) := hg _
      _ = Matrix.toLin' u (A x) := (hAu x).symm
      _ = Matrix.toLin' u (Matrix.toLin' g.val x) := by rw [hg]
  · apply (matrix_chain_action_iff h p g).mpr
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul, map_mul]
    apply LinearMap.ext
    intro x
    change Matrix.toLin' g.val (Matrix.toLin' h x) =
      Matrix.toLin' p (Matrix.toLin' g.val x)
    calc
      Matrix.toLin' g.val (Matrix.toLin' h x) = A (Matrix.toLin' h x) := hg _
      _ = Matrix.toLin' p (A x) := (hAp x).symm
      _ = Matrix.toLin' p (Matrix.toLin' g.val x) := by rw [hg]

theorem matrix_chain_bound_attained {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) (k
    : ℕ) :
    matrixPowerRank X k ≤ matrixPowerRank (matrixRaising n) k := by
  change powerRank (Matrix.toLin' X) k ≤ matrixPowerRank (matrixRaising n) k
  rw [matrix_string_ranks]
  have hnil : IsNilpotent (Matrix.toLin' X) := (matrix_chain_nilpotent_iff X).2 hx
  simpa [finrank_pi] using (chain_rank_upper hnil k)

end BMSZ.Counting.Analytic
