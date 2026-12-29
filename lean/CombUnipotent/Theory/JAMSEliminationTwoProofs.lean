import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Rotation words and pivots for the real determinant one group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix
open scoped Real

theorem upper_rotation_word (t : ℝ) :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * (!![1, 0; -t, 1] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem pivot_decomposition (a b c d : ℝ) (ha : a ≠ 0) (hd : a * d - b * c = 1) :
    (!![1, 0; c / a, 1] : Matrix (Fin 2) (Fin 2) ℝ) * (!![a, 0; 0, a⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) * (!![1, b / a; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; c, d] := by
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring_nf <;>
    linarith only [hd]

theorem reflection_det :
    (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  simp [Matrix.det_fin_two_of]

end BMSZ.Theory.Paper.JAMS.RankTwo
