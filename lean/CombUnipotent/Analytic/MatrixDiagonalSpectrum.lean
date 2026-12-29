import CombUnipotent.Analytic.MatrixDiagonalAction
import CombUnipotent.Analytic.DiagonalLieWeights
import CombUnipotent.Analytic.StandardDiagonalPeriods

/-! # Adjoint weights of a diagonal matrix -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_standard_distinct {n : ℕ} :
    Function.Injective (standardDiagonal n) := by
  intro i j hh
  unfold standardDiagonal at hh
  apply Fin.ext
  apply Nat.cast_injective (R := ℂ)
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  exact sub_right_inj.mp hh

theorem matrix_standard_integral_step {n : ℕ} (i j : Fin n) :
    ∃ k : ℤ, standardDiagonal n i - standardDiagonal n j = 2 * (k : ℂ) := by
  refine ⟨(j.val : ℤ) - (i.val : ℤ), ?_⟩
  rw [matrix_standard_weight]
  push_cast <;> rfl

end BMSZ.Counting.Analytic
