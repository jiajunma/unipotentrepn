import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel

/-! # Scalar multiplication factors through the matrix chart polynomial -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ))

/-- Scalar multiplication factors through the matrix chart polynomial. -/
theorem matrix_chart_scalar (a : ℂ) (l : Dual ℂ E) :
    matrixChartPolynomial b (a • l) = MvPolynomial.C a * matrixChartPolynomial b l := by
  apply BMSZ.Orbit.Eigenflag.polynomial_ext b
  intro y
  simp [map_mul, MvPolynomial.aeval_C, matrix_chart_entry_eval b, smul_eq_mul]

end BMSZ.Theory.LeviExtension.Effective
