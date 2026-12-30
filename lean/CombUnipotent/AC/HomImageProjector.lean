import CombUnipotent.AC.HomPoints
import CombUnipotent.AC.HomCompactMatrix
import CombUnipotent.AC.HomAxes
import CombUnipotent.Theory.JAMSUnitaryForms
import CombUnipotent.Analysis.IntegralFockRotate
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The orthogonal image projector and its commuting operators -/

namespace BMSZ.AC.TypeA.HomNull
open BMSZ BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol BMSZ.AC.TypeA.HomCompact
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.Theory.Paper.JAMS.PolarPath
open Matrix Module
open scoped Classical ComplexConjugate
set_option maxHeartbeats 850000

/-- The orthogonal projector fixes the image and has the same left annihilator as the matrix. -/
theorem image_projector {n N : ℕ} (B : Matrix (Fin n) (Fin N) ℂ) :
  ∃ P : Matrix (Fin n) (Fin n) ℂ, Pᴴ = P ∧ P * B = B ∧
        ∀ (m : ℕ) (C : Matrix (Fin m) (Fin n) ℂ), C * B = 0 → C * P = 0 := by
  have hmul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℂ)
      (D : Matrix (Fin b) (Fin c) ℂ) :
      Matrix.toEuclideanLin (A * D) =
        (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin D) := by
    simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul]
  let U := LinearMap.range (Matrix.toEuclideanLin B)
  let T := U.starProjection.toLinearMap
  obtain ⟨P, hP⟩ := Matrix.toEuclideanLin.surjective T
  refine ⟨P, ?_, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hP]
    exact U.starProjection_isSymmetric.adjoint_eq
  · apply Matrix.toEuclideanLin.injective
    rw [hmul, hP]
    apply LinearMap.ext
    intro x
    change U.starProjection (Matrix.toEuclideanLin B x) =
      Matrix.toEuclideanLin B x
    rw [Submodule.starProjection_eq_self_iff]
    exact ⟨x, rfl⟩
  · intro m C hC
    apply Matrix.toEuclideanLin.injective
    rw [hmul, hP, map_zero]
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := U.starProjection_apply_mem x
    change Matrix.toEuclideanLin C (U.starProjection x) = 0
    rw [← hy]
    change ((Matrix.toEuclideanLin C).comp (Matrix.toEuclideanLin B)) y = 0
    rw [← hmul, hC, map_zero, LinearMap.zero_apply]

/-- A Hermitian operator preserving the image commutes with its orthogonal projector. -/
theorem range_commutes {n N : ℕ} {B : Matrix (Fin n) (Fin N) ℂ} {P : Matrix (Fin n) (Fin n) ℂ} (hp : P * B = B)
    (hk : ∀ (m : ℕ) (C : Matrix (Fin m) (Fin n) ℂ), C * B = 0 → C * P = 0)
    (ha : Pᴴ = P) {D : Matrix (Fin n) (Fin n) ℂ} {E : Matrix (Fin N) (Fin N) ℂ}
    (hd : Dᴴ = D) (h : D * B = B * E) :
  D * P = P * D := by
  have h₁ : (P * D - D) * B = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, h, ← Matrix.mul_assoc, hp, sub_self]
  have h₂ : P * D * P = D * P := by
    have h₃ := hk n (P * D - D) h₁
    rw [Matrix.sub_mul, sub_eq_zero] at h₃
    exact h₃
  have h₄ := congrArg Matrix.conjTranspose h₂
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, ha, hd, ← Matrix.mul_assoc] at h₄
  exact h₂.symm.trans h₄

end BMSZ.AC.TypeA.HomNull
