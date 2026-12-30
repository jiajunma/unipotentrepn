import CombUnipotent.LeviExtension.MatrixChartDualSum
import CombUnipotent.LeviExtension.MatrixChartVariable
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel

/-! # Chart polynomial evaluation recovers the functional -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ))
    {D : Type} [CommRing D] [Algebra ℂ D]

/-- Chart polynomial evaluation recovers the functional. -/
theorem matrix_chart_value (d : Dual ℂ E →ₗ[ℂ] D) (l : Dual ℂ E) :
    matrixChartEvaluation b d (matrixChartPolynomial b l) = d l := by
  have h := congrArg d (matrix_chart_dual_sum b l)
  simp only [map_sum, map_smul] at h
  simp only [matrixChartPolynomial, matrixChartEvaluation, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  simpa only [Algebra.smul_def] using h

end BMSZ.Theory.LeviExtension.Effective
