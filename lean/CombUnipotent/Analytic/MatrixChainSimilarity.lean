import CombUnipotent.Analytic.MatrixRaising
import CombUnipotent.Orbit.JordanSimilarity

/-! # Linear changes of basis on full matrix conjugacy classes -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_chain_change_injective {ι : Type*} [Fintype ι] [DecidableEq ι] (u : (Matrix ι ι
    ℂ)ˣ) (v : (Matrix ι ι ℂ)ˣ) (he : ∀ x, Matrix.toLin' u.val x = Matrix.toLin' v.val x) :
    u = v := by
  apply Units.ext
  exact Matrix.toLin'.injective (LinearMap.ext he)

theorem matrix_chain_change_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] (u : (Matrix ι ι ℂ)ˣ)
    (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (he : ∀ x, Matrix.toLin' u.val x = A x) (x : ι → ℂ) :
    Matrix.toLin' (u⁻¹).val x = A.symm x := by
  apply A.injective
  rw [A.apply_symm_apply, ← he]
  change (Matrix.toLinAlgEquiv' u.val * Matrix.toLinAlgEquiv' (u⁻¹).val) x = x
  rw [← map_mul, Units.mul_inv, map_one]
  all_goals rfl

theorem matrix_chain_transport {ι : Type*} [Fintype ι] [DecidableEq ι] (u : (Matrix ι ι ℂ)ˣ) (X :
    Matrix ι ι ℂ) (v : ι → ℂ) :
    Matrix.toLin' (unitAdj (Matrix ι ι ℂ) u X) (Matrix.toLin' u.val v) = Matrix.toLin' u.val
      (Matrix.toLin' X v) := by
  have h : unitAdj (Matrix ι ι ℂ) u X * u.val = u.val * X := by
    change (u.val * X * (u⁻¹).val) * u.val = u.val * X
    simp [mul_assoc]
  have h' := congrArg (fun Y : Matrix ι ι ℂ => Matrix.toLinAlgEquiv' Y) h
  simp only [map_mul] at h'
  simpa using DFunLike.congr_fun h' v

theorem matrix_chain_similarity_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (u : (Matrix ι ι
    ℂ)ˣ) (d : ι → ℂ) (x : ι → ℂ) :
    Matrix.toLin' (unitAdj (Matrix ι ι ℂ) u (Matrix.diagonal d)) (Matrix.toLin' u.val x) =
      Matrix.toLin' u.val (fun j ↦ d j * x j) := by
  have h : unitAdj (Matrix ι ι ℂ) u (Matrix.diagonal d) * u.val =
      u.val * Matrix.diagonal d := by
    change (u.val * Matrix.diagonal d * (u⁻¹).val) * u.val =
      u.val * Matrix.diagonal d
    simp [mul_assoc]
  have hm := congrArg (fun A => Matrix.toLinAlgEquiv' A) h
  simp only [map_mul] at hm
  have hx := congrArg (fun f => f x) hm
  change Matrix.toLinAlgEquiv' (unitAdj (Matrix ι ι ℂ) u (Matrix.diagonal d))
      (Matrix.toLinAlgEquiv' u.val x) =
    Matrix.toLinAlgEquiv' u.val
      (Matrix.toLinAlgEquiv' (Matrix.diagonal d) x) at hx
  have hd : Matrix.toLinAlgEquiv' (Matrix.diagonal d) x =
      fun j ↦ d j * x j := by
    funext j
    exact Matrix.mulVec_diagonal d x j
  rw [hd] at hx
  exact hx

end BMSZ.Counting.Analytic
