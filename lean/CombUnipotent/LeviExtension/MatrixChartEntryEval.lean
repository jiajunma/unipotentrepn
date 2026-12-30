import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel

/-! # Evaluation of the matrix chart polynomial recovers l y -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ))

/-- Evaluation of the matrix chart polynomial recovers l y. -/
theorem matrix_chart_entry_eval (l : Dual ℂ E) (y : E) :
    MvPolynomial.aeval (b y) (matrixChartPolynomial b l) = l y := by
  have h := BMSZ.Orbit.Eigenflag.linear_coordinate_sum
    (l.comp b.symm.toLinearMap) (b y)
  simpa [matrixChartPolynomial, map_sum, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, LinearMap.comp_apply, smul_eq_mul, mul_comm] using h

end BMSZ.Theory.LeviExtension.Effective
