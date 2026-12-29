import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Signed roots and one full turn of a coordinate circle -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Matrix Real
open scoped Matrix.Norms.Operator

theorem signed_single_commute {ι : Type} [DecidableEq ι] [Fintype ι] (ε : ι → ℂ) (i j : ι)
    (h : ε i = ε j) :
    diagonal ε * (single i j 1 : Matrix ι ι ℂ) = (single i j 1 : Matrix ι ι ℂ) * diagonal ε := by
  apply Matrix.ext
  intro a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hi : i = a
  · by_cases hj : j = b
    · subst a
      subst b
      simp [Matrix.single_apply, h]
    · simp [Matrix.single_apply, hi, hj]
  · simp [Matrix.single_apply, hi]

theorem root_difference_skew {ι : Type} [DecidableEq ι] (i j : ι) :
    ((single i j 1 : Matrix ι ι ℂ) - (single j i 1 : Matrix ι ι ℂ))ᴴ = -((single i j 1 : Matrix ι ι ℂ) - (single j i 1 : Matrix ι ι ℂ)) := by
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_single, star_one, neg_sub]

theorem imaginary_entry_skew {ι : Type} [DecidableEq ι] (i : ι) :
    (Complex.I • (single i i 1 : Matrix ι ι ℂ))ᴴ = -(Complex.I • (single i i 1 : Matrix ι ι ℂ)) := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_single, star_one,
    Complex.star_def, Complex.conj_I, neg_smul]

theorem coordinate_line_diagonal {ι : Type} [DecidableEq ι] (i : ι) (t : ℝ) :
    t • (Complex.I • (single i i 1 : Matrix ι ι ℂ)) = Matrix.diagonal (fun k ↦ if k = i then (t : ℂ) * Complex.I else 0) := by
  ext j k
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp [Matrix.smul_apply, Matrix.single_apply, Matrix.diagonal_apply,
        Complex.real_smul, smul_eq_mul]
    · simp [Matrix.smul_apply, Matrix.single_apply, Matrix.diagonal_apply,
        Complex.real_smul, smul_eq_mul, hk, Ne.symm hk]
  · by_cases hk : k = i
    · subst k
      simp [Matrix.smul_apply, Matrix.single_apply, Matrix.diagonal_apply,
        Complex.real_smul, smul_eq_mul, hj, Ne.symm hj]
    · simp [Matrix.smul_apply, Matrix.single_apply, Matrix.diagonal_apply,
        Complex.real_smul, smul_eq_mul, hj, Ne.symm hj, hk, Ne.symm hk]

theorem coordinate_diagonal_period {ι : Type} [DecidableEq ι] [Fintype ι] (i : ι) :
    NormedSpace.exp (Matrix.diagonal (fun k ↦ if k = i then ((2 * π : ℝ) : ℂ) * Complex.I else 0)) = (1 : Matrix ι ι ℂ) := by
  letI : NormedAlgebra ℚ ℂ := NormedAlgebra.restrictScalars ℚ ℝ ℂ
  rw [Matrix.exp_diagonal]
  trans Matrix.diagonal (1 : ι → ℂ)
  · apply congrArg Matrix.diagonal
    funext k
    simp only [Pi.exp_def, Pi.one_apply]
    by_cases h : k = i
    · rw [if_pos h, ← Complex.exp_eq_exp_ℂ]
      push_cast
      exact Complex.exp_two_pi_mul_I
    · rw [if_neg h, ← Complex.exp_eq_exp_ℂ, Complex.exp_zero]
  · exact Matrix.diagonal_one

theorem recover_pair_in_span {V : Type} [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V)
    (x y : V) (hp : x - y ∈ S) (hq : Complex.I • (x + y) ∈ S) :
    x ∈ S ∧ y ∈ S := by
  have hs := S.smul_mem (-Complex.I) hq
  rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at hs
  constructor
  · have hx := S.smul_mem (1 / 2 : ℂ) (S.add_mem hs hp)
    have he : (1 / 2 : ℂ) • ((x + y) + (x - y)) = x := by module
    rw [he] at hx
    exact hx
  · have hy := S.smul_mem (1 / 2 : ℂ) (S.sub_mem hs hp)
    have he : (1 / 2 : ℂ) • ((x + y) - (x - y)) = y := by module
    rw [he] at hy
    exact hy

end BMSZ.Theory.Paper.JAMS.Minimal
