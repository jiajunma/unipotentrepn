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

theorem cayley_right_inverse :
    !![(1 : ℂ), Complex.I; 1, -Complex.I] * !![(1 : ℂ) / 2, 1 / 2; -Complex.I / 2, Complex.I / 2] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

theorem cayley_pairing :
    (!![(1 : ℂ), Complex.I; 1, -Complex.I])ᴴ * !![(1 : ℂ), 0; 0, -1] * !![(1 : ℂ), Complex.I; 1, -Complex.I] = (2 * Complex.I) • !![(0 : ℂ), 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_I, Matrix.smul_apply, smul_eq_mul,
      Complex.I_mul_I] <;>
    ring

theorem real_conjugate_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.of (fun i j ↦ (A i j : ℂ)))ᴴ = (Matrix.of (fun i j ↦ (A i j : ℂ)))ᵀ := by
  apply Matrix.ext
  intro i j
  simp [Complex.star_def]

end BMSZ.Theory.Paper.JAMS.RankTwo
