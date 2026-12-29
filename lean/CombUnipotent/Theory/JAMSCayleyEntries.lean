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

theorem cayley_left_inverse :
    !![(1 : ℂ) / 2, 1 / 2; -Complex.I / 2, Complex.I / 2] * !![(1 : ℂ), Complex.I; 1, -Complex.I] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, smul_eq_mul, Complex.I_mul_I] <;>
    ring_nf <;>
    simp [Complex.I_sq]

theorem transpose_from_alternating {A : Matrix (Fin 2) (Fin 2) ℂ} (hd : A.det = 1)
    (h : Aᴴ * !![(0 : ℂ), 1; -1, 0] * A = Aᵀ * !![(0 : ℂ), 1; -1, 0] * A) :
    Aᴴ = Aᵀ := by
  let K : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; -1, 0]
  change Aᴴ * K * A = Aᵀ * K * A at h
  have h' : Aᴴ * K = Aᵀ * K := by
    have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M * A.adjugate) h
    simpa [Matrix.mul_assoc, Matrix.mul_adjugate, hd] using h₁
  have hKK : K * K = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        Matrix.neg_apply] <;> ring
  have h₂ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M * K) h'
  have h₃ : -(Aᴴ) = -(Aᵀ) := by
    simpa [Matrix.mul_assoc, hKK, mul_neg] using h₂
  simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => -M) h₃

theorem conjugate_transpose_real {A : Matrix (Fin 2) (Fin 2) ℂ} (ha : Aᴴ = Aᵀ) :
    Matrix.of (fun i j ↦ ((A i j).re : ℂ)) = A := by
  apply Matrix.ext
  intro i j
  change ((A i j).re : ℂ) = A i j
  have h : star (A i j) = A i j := by
    simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B j i) ha
  have him : -(A i j).im = (A i j).im := by
    simpa only [Complex.star_def, Complex.conj_im] using congrArg Complex.im h
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    linarith

theorem cayley_diagonal (a b : ℝ) :
    !![(1 : ℂ), Complex.I; 1, -Complex.I] * !![(a : ℂ), 0; 0, (b : ℂ)] * !![(1 : ℂ) / 2, 1 / 2; -Complex.I / 2, Complex.I / 2] = !![(((a+b)/2 : ℝ) : ℂ), (((a-b)/2 : ℝ) : ℂ); (((a-b)/2 : ℝ) : ℂ), (((a+b)/2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

end BMSZ.Theory.Paper.JAMS.RankTwo
