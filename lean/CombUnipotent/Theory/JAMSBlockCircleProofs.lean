import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! # The first block and its doubled circle -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Matrix Real
open scoped Matrix.Norms.Operator

theorem first_singles {p q : ℕ} :
    (Matrix.diagonal (Sum.elim (fun _ : Fin p ↦ (2 * Complex.I : ℂ)) (fun _ : Fin q ↦ 0))) = (2 * Complex.I : ℂ) •
      ∑ i : Fin p, (Matrix.single (Sum.inl i) (Sum.inl i) 1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases h : i = j
      · subst j
        simp [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.single_apply]
      · simp [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.single_apply, ite_and, h, Ne.symm h]
    | inr j =>
      simp [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.single_apply]
  | inr i =>
    cases j <;> simp [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.single_apply]

theorem imaginary_projector_skew {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℂ)
    (hj : Jᴴ = J) :
    (Complex.I • (1 + J))ᴴ = -(Complex.I • (1 + J)) := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    hj, ← starRingEnd_apply, Complex.conj_I, neg_smul]

theorem commute_projector {ι : Type} [Fintype ι] [DecidableEq ι] (g J : Matrix ι ι ℂ)
    (h : g * J = J * g) :
    g * (Complex.I • (1 + J)) = (Complex.I • (1 + J)) * g := by
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, mul_one, one_mul]

end BMSZ.Theory.Paper.JAMS.Minimal
