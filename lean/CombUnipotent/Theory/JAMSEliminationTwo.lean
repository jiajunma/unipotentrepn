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

theorem nonzero_second_pivot (g : Matrix (Fin 2) (Fin 2) ℝ) (hd : g.det = 1) (ha : g 0 0 = 0) :
    ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * g) 0 0 ≠ 0 := by
  rw [Matrix.det_fin_two] at hd
  intro h
  have h10 : g 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  simp [ha, h10] at hd

theorem reflection_square :
    (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![-1, 0; 0, 1] = 1 := by simp [Matrix.mul_fin_two, Matrix.one_fin_two]

theorem positive_scale_det (a : ℝ) (ha : 0 < a) :
    (Real.sqrt a)⁻¹ ^ 2 * a = 1 := by rw [inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']

end BMSZ.Theory.Paper.JAMS.RankTwo
