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

theorem first_projector {p q : ℕ} :
    (Matrix.diagonal (Sum.elim (fun _ : Fin p ↦ (2 * Complex.I : ℂ)) (fun _ : Fin q ↦ 0))) = Complex.I • ((1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) +
      (Matrix.diagonal (Sum.elim (fun _ : Fin p ↦ (1 : ℂ)) (fun _ : Fin q ↦ -1)))) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    cases i <;> simp [Matrix.diagonal_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring
  · simp [Matrix.diagonal_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hij]

theorem circle_winding_return (n : ℕ) :
    NormedSpace.exp ((2 * π : ℝ) • ((n : ℂ) * Complex.I)) = 1 := by
  have h : Complex.exp ((n : ℂ) * (2 * (π : ℂ) * Complex.I)) = 1 := by
    simp only [Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [← Complex.exp_eq_exp_ℂ, ← h]
  congr 1
  simp only [Complex.real_smul, smul_eq_mul]
  push_cast
  ring

theorem compact_commutes_metric {ι : Type} [Fintype ι] [DecidableEq ι] (g J : Matrix ι ι ℂ)
    (hu : g * gᴴ = 1) (hj : gᴴ * J * g = J) :
    g * J = J * g := by
  have h := congrArg (fun M => g * M) hj
  simp only [← mul_assoc, hu, one_mul] at h
  exact h.symm

theorem commute_projector_exp {ι : Type} [Fintype ι] [DecidableEq ι] (g B : Matrix ι ι ℂ)
    (h : g * B = B * g) (t : ℝ) :
    g * NormedSpace.exp (t • B) = NormedSpace.exp (t • B) * g := by
  letI : NormedAlgebra ℚ ℂ := NormedAlgebra.restrictScalars ℚ ℝ ℂ
  apply Commute.exp_right
  change g * (t • B) = (t • B) * g
  rw [mul_smul_comm, h, smul_mul_assoc]

end BMSZ.Theory.Paper.JAMS.Minimal
