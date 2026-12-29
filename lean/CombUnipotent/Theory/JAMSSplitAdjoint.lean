import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The adjoint matrices of the split one parameter subgroups -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix
open scoped Real

theorem rotation_det (t : ℝ) :
    (!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  rw [Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add]
  simpa only [pow_two] using Real.cos_sq_add_sin_sq t

theorem shear_conjugate_lower (t : ℝ) :
    (!![1,0;t,1] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1,0;-t,1] = (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem matrix_conjugate_tangent (A B Y : Matrix (Fin 2) (Fin 2) ℝ)
    (c : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hc : ∀ i j, HasDerivAt (fun t ↦ c t i j) (Y i j) 0)
    (i j : Fin 2) :
    HasDerivAt (fun t ↦ (A * c t * B) i j) ((A * Y * B) i j) 0 := by
  have hleft : ∀ k j : Fin 2, HasDerivAt (fun t ↦ (A * c t) k j) ((A * Y) k j) 0 := by
    intro k j
    rw [show (fun t ↦ (A * c t) k j) =
        (fun t ↦ A k 0 * c t 0 j + A k 1 * c t 1 j) by
      funext t
      simp [Matrix.mul_apply, Fin.sum_univ_two]]
    rw [show (A * Y) k j = A k 0 * Y 0 j + A k 1 * Y 1 j by
      simp [Matrix.mul_apply, Fin.sum_univ_two]]
    exact ((hc 0 j).const_mul (A k 0)).add ((hc 1 j).const_mul (A k 1))
  rw [show (fun t ↦ (A * c t * B) i j) =
      (fun t ↦ (A * c t) i 0 * B 0 j + (A * c t) i 1 * B 1 j) by
    funext t
    simp [Matrix.mul_apply, Fin.sum_univ_two]]
  rw [show (A * Y * B) i j =
      (A * Y) i 0 * B 0 j + (A * Y) i 1 * B 1 j by
    simp [Matrix.mul_apply, Fin.sum_univ_two]]
  exact ((hleft i 0).mul_const (B 0 j)).add ((hleft i 1).mul_const (B 1 j))

theorem split_entry_diagonal (t : ℝ) :
    Matrix.diagonal (fun i : Fin 2 ↦ Real.exp (t * ![(1 : ℝ),-1] i)) = (!![Real.exp t, 0; 0, Real.exp (-t)] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]

end BMSZ.Theory.Paper.JAMS.RankTwo
