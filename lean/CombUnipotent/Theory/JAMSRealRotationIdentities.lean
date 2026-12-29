import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Real rotation and shear curves and their tangents -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix
open scoped Real

theorem matrix_unit_square :
    (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by rw [Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem lower_entry_matrix (t : ℝ) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; t, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, smul_eq_mul]

end BMSZ.Theory.Paper.JAMS.RankTwo
