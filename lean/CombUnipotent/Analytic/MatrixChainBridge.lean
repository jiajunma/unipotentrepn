import CombUnipotent.Analytic.MatrixGrading
import Mathlib.Algebra.Lie.Matrix
import CombUnipotent.CountingProof.NeutralOperators

/-! # Matrix nilpotence and the endomorphism representation of the commutant -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_chain_power_kernel {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (k :
    ℕ) :
    ker (Matrix.toLin' X ^ k) = ker (Matrix.toLin' (X ^ k)) := by
  have h : Matrix.toLin' (X ^ k) = Matrix.toLin' X ^ k :=
    map_pow (Matrix.toLinAlgEquiv' : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ)) X k
  rw [h]

theorem matrix_chain_difference {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (Y :
    Matrix ι ι ℂ) :
    Matrix.toLin' ⁅X, Y⁆ = Neutral.difference (Matrix.toLin' X) (Matrix.toLin' X) (Matrix.toLin'
      Y) := by
  exact ((@lieEquivMatrix' ℂ _ ι _ _).symm).map_lie X Y

theorem matrix_chain_centralizer {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (Y :
    Matrix ι ι ℂ) :
    Y ∈ lieFix X ↔ Matrix.toLin' Y ∈ ker (Neutral.difference (Matrix.toLin' X) (Matrix.toLin'
      X)) := by
  let L : Matrix ι ι ℂ ≃ₗ⁅ℂ⁆ Module.End ℂ (ι → ℂ) :=
    (@lieEquivMatrix' ℂ _ ι _ _).symm
  change ⁅X, Y⁆ = 0 ↔ ⁅L X, L Y⁆ = 0
  rw [← L.map_lie]
  constructor
  · intro h
    rw [h]
    exact map_zero L
  · intro h
    apply L.injective
    rw [map_zero]
    exact h

theorem matrix_chain_intertwiner {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (Y :
    Matrix ι ι ℂ) (P : Matrix ι ι ℂ) :
    P * X = Y * P ↔ ∀ x, Matrix.toLin' Y (Matrix.toLin' P x) = Matrix.toLin' P (Matrix.toLin' X
      x) := by
  rw [← (Matrix.toLinAlgEquiv' : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ)).injective.eq_iff,
    map_mul, map_mul]
  constructor
  · intro h x
    exact (congrArg (fun f : Module.End ℂ (ι → ℂ) => f x) h).symm
  · intro h
    apply LinearMap.ext
    intro x
    exact (h x).symm

theorem chain_triple_lie_map {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ
    M] (A : L ≃ₗ⁅ℂ⁆ M) {p q r : L} (t : Triple p q r) :
    Triple (A p) (A q) (A r) := by
  rcases t with t | t
  · left
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun h => t.h_ne_zero (A.injective (by simpa using h))
    · rw [← A.map_lie, t.lie_e_f]
    · rw [← A.map_lie, t.lie_h_e_nsmul, map_nsmul]
    · rw [← A.map_lie, t.lie_h_f_nsmul, map_neg, map_nsmul]
  · right
    rcases t with ⟨hp, hq, hr⟩
    exact ⟨by rw [hp, map_zero], by rw [hq, map_zero], by rw [hr, map_zero]⟩

theorem matrix_chain_preserves_nilpotence {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι
    ℂ) (u : (Matrix ι ι ℂ)ˣ) :
    IsNilpotent (unitAdj (Matrix ι ι ℂ) u X) ↔ IsNilpotent X := by
  let e : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix ι ι ℂ :=
    MulSemiringAction.toAlgEquiv ℂ (Matrix ι ι ℂ) (ConjAct.toConjAct u)
  have he (Y : Matrix ι ι ℂ) :
      e Y = unitAdj (Matrix ι ι ℂ) u Y := rfl
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply e.injective
    rw [map_pow, he, hn, map_zero]
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← he X, ← map_pow, hn, map_zero]

theorem matrix_chain_nilpotent_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    IsNilpotent (Matrix.toLin' X) ↔ IsNilpotent X := by
  let A := (Matrix.toLinAlgEquiv' : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ))
  change IsNilpotent (A X) ↔ IsNilpotent X
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, A.injective ?_⟩
    rw [map_pow, map_zero]
    exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← map_pow, hk, map_zero]

theorem matrix_chain_fix_image {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    (lieFix X).map (Matrix.toLin' : Matrix ι ι ℂ ≃ₗ[ℂ] Module.End ℂ (ι → ℂ)).toLinearMap = ker
      (Neutral.difference (Matrix.toLin' X) (Matrix.toLin' X)) := by
  let L := (@lieEquivMatrix' ℂ _ ι _ _).symm
  ext Z
  constructor
  · rintro ⟨Y, hY, rfl⟩
    change ⁅X, Y⁆ = 0 at hY
    change ⁅L X, L Y⁆ = 0
    rw [← L.map_lie, hY, map_zero]
  · intro hZ
    obtain ⟨Y, rfl⟩ := L.surjective Z
    refine ⟨Y, ?_, rfl⟩
    change ⁅L X, L Y⁆ = 0 at hZ
    rw [← L.map_lie] at hZ
    change ⁅X, Y⁆ = 0
    apply L.injective
    change L ⁅X, Y⁆ = L 0
    rw [map_zero]
    exact hZ

theorem matrix_chain_action_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (Y :
    Matrix ι ι ℂ) (u : (Matrix ι ι ℂ)ˣ) :
    Y = unitAdj (Matrix ι ι ℂ) u X ↔ (u : Matrix ι ι ℂ) * X = Y * (u : Matrix ι ι ℂ) := by
  change Y = (u : Matrix ι ι ℂ) * X * (↑(u⁻¹) : Matrix ι ι ℂ) ↔ _
  constructor
  · intro h
    rw [h]
    simp [mul_assoc]
  · intro h
    rw [h]
    simp [mul_assoc]

end BMSZ.Counting.Analytic
