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

theorem diagonal_rotation_word (a : ℝ) (ha : a ≠ 0) :
    (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * (!![1, 0; -a⁻¹, 1] : Matrix (Fin 2) (Fin 2) ℝ) * (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = (!![a, 0; 0, a⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, ha] <;> field_simp <;> ring

theorem scalar_det_two (a : ℝ) :
    (Matrix.scalar (Fin 2) a).det = a ^ 2 := by
  simp [Matrix.scalar, Matrix.det_diagonal, Fin.prod_univ_two, pow_two]

theorem positive_double_sign (a b c : ℝ) (ha : a = 1 ∨ a = -1) (hb : b ≠ 0)
    (hc : c = if 0 < b then a else -a) :
    0 < a * b * c := by
  by_cases h : 0 < b
  · rw [hc, if_pos h]
    rcases ha with ha | ha <;> rw [ha] <;> ring_nf <;> linarith
  · have hb' : b < 0 := lt_of_le_of_ne (le_of_not_gt h) hb
    rw [hc, if_neg h]
    rcases ha with ha | ha <;> rw [ha] <;> ring_nf <;> linarith

end BMSZ.Theory.Paper.JAMS.RankTwo
