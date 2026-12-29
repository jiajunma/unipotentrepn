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

theorem first_phase {p q : ℕ} :
    (Matrix.diagonal (Sum.elim (fun _ : Fin p ↦ (2 * Complex.I : ℂ)) (fun _ : Fin q ↦ 0))).trace / 2 = (p : ℂ) * Complex.I := by
  simp [Matrix.trace_diagonal, Fintype.sum_sum_type, nsmul_eq_mul] <;> ring

theorem first_projector_return {p q : ℕ} :
    NormedSpace.exp ((2 * π : ℝ) • (Matrix.diagonal (Sum.elim (fun _ : Fin p ↦ (2 * Complex.I : ℂ)) (fun _ : Fin q ↦ 0)))) = 1 := by
  letI : NormedAlgebra ℚ ℂ := NormedAlgebra.restrictScalars ℚ ℝ ℂ
  have hdiag :
      (2 * π : ℝ) •
          Matrix.diagonal
            (Sum.elim (fun _ : Fin p ↦ (2 * Complex.I : ℂ))
              (fun _ : Fin q ↦ 0)) =
        Matrix.diagonal
          (fun k : Fin p ⊕ Fin q ↦
            (2 * π : ℝ) •
              Sum.elim (fun _ : Fin p ↦ (2 * Complex.I : ℂ))
                (fun _ : Fin q ↦ 0) k) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  rw [hdiag, Matrix.exp_diagonal]
  trans Matrix.diagonal (1 : (Fin p ⊕ Fin q) → ℂ)
  · apply congrArg Matrix.diagonal
    funext k
    simp only [Pi.exp_def]
    cases k with
    | inl i =>
        change NormedSpace.exp ((2 * π : ℝ) • (2 * Complex.I : ℂ)) = 1
        rw [← Complex.exp_eq_exp_ℂ, Complex.real_smul]
        have harg :
            ((2 * π : ℝ) : ℂ) * (2 * Complex.I) =
              (2 * π * Complex.I : ℂ) + (2 * π * Complex.I : ℂ) := by
          push_cast
          ring
        rw [harg, Complex.exp_add]
        simp [Complex.exp_two_pi_mul_I]
    | inr j =>
        change NormedSpace.exp ((2 * π : ℝ) • (0 : ℂ)) = 1
        rw [← Complex.exp_eq_exp_ℂ]
        simp
  · exact Matrix.diagonal_one

end BMSZ.Theory.Paper.JAMS.Minimal
