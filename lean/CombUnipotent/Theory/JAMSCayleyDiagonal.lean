import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The conjugated split diagonal and the real determinant -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix
open scoped ComplexConjugate

theorem real_diagonal_cast (a b : ℝ) :
    Matrix.of (fun i j ↦ ((!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ) i j : ℂ)) = !![(a : ℂ), 0; 0, (b : ℂ)] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

theorem diagonal_determinant_real (t : ℝ) :
    (!![Real.exp t, 0; 0, Real.exp (-t)]).det = 1 := by
  rw [Matrix.det_fin_two_of, ← Real.exp_add]
  simp

end BMSZ.Theory.Paper.JAMS.RankTwo
