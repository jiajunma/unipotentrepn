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

/-! # The alternating pairing and its Cayley matrix in size two -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix
open scoped ComplexConjugate

theorem alternating_transpose (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Aᵀ * !![(0 : ℂ), 1; -1, 0] * A = A.det • !![(0 : ℂ), 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem real_cast_determinant (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.of (fun i j ↦ (A i j : ℂ))).det = (A.det : ℂ) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  push_cast <;> ring

theorem real_cast_product (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.of (fun i j ↦ ((A * B) i j : ℂ)) = Matrix.of (fun i j ↦ (A i j : ℂ)) * Matrix.of (fun i j ↦ (B i j : ℂ)) := by
  apply Matrix.ext
  simp [Matrix.mul_apply, Fin.sum_univ_two]

end BMSZ.Theory.Paper.JAMS.RankTwo
