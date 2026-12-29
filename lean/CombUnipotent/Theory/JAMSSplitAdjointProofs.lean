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

theorem rotation_conjugate_lower (t : ℝ) :
    (!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * (!![Real.cos (-t), Real.sin (-t); -Real.sin (-t), Real.cos (-t)] : Matrix (Fin 2) (Fin 2) ℝ) = (Real.sin t * Real.cos t) • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) - (Real.sin t ^ 2) • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) + (Real.cos t ^ 2 - Real.sin t ^ 2) • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg] <;>
    ring

theorem diagonal_conjugate_lower (t : ℝ) :
    (!![Real.exp t, 0; 0, Real.exp (-t)] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * (!![Real.exp (-t), 0; 0, Real.exp t] : Matrix (Fin 2) (Fin 2) ℝ) = (Real.exp (-2 * t)) • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [neg_mul, h]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem diagonal_conjugate_upper (t : ℝ) :
    (Real.exp (-2 * t)) • ((!![Real.exp t, 0; 0, Real.exp (-t)] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * (!![Real.exp (-t), 0; 0, Real.exp t] : Matrix (Fin 2) (Fin 2) ℝ)) = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h : Real.exp (-(2 * t)) * (Real.exp t * Real.exp t) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h]

theorem upper_unit_square :
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem upper_tangent (i j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ ((1 : Matrix (Fin 2) (Fin 2) ℝ) + t • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) i j) ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j) 0 := by
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using!
    ((hasDerivAt_id' (0 : ℝ)).mul_const
      ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j)).const_add
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)

theorem split_height_bound (t : ℝ) (ht : 0 ≤ t) :
    1 + ∑ i : Fin 2, ∑ j : Fin 2, (‖(!![Real.exp t, 0; 0, Real.exp (-t)] : Matrix (Fin 2) (Fin 2) ℝ) i j‖ + ‖(!![Real.exp (-t), 0; 0, Real.exp t] : Matrix (Fin 2) (Fin 2) ℝ) i j‖) ≤ 5 * Real.exp t := by
  have h1 : (1 : ℝ) ≤ Real.exp t := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr ht
  have h2 : Real.exp (-t) ≤ Real.exp t :=
    Real.exp_le_exp.mpr (by linarith)
  simp [Fin.sum_univ_two, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t),
    abs_of_pos (Real.exp_pos (-t))]
  linarith only [h1, h2]

end BMSZ.Theory.Paper.JAMS.RankTwo
