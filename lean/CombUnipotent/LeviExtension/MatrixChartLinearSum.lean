import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel

/-! # Linearity of the matrix chart polynomial -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ))

/-- Linearity of the matrix chart polynomial. -/
theorem matrix_chart_linear_sum (l m : Dual ℂ E) :
    matrixChartPolynomial b (l + m) = matrixChartPolynomial b l + matrixChartPolynomial b m := by
  apply BMSZ.Orbit.Eigenflag.polynomial_ext b
  intro y
  simp only [map_add, matrix_chart_entry_eval b, LinearMap.add_apply]

end BMSZ.Theory.LeviExtension.Effective
