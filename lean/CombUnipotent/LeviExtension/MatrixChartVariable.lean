import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.Orbit.Eigenflag.LinearModel

/-! # The evaluation map satisfies the defining variable law -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ))
    {D : Type} [CommRing D] [Algebra ℂ D]

/-- The evaluation map satisfies the defining variable law. -/
theorem matrix_chart_variable (d : Dual ℂ E →ₗ[ℂ] D) (i : ι) :
    matrixChartEvaluation b d (MvPolynomial.X i) = d ((LinearMap.proj i).comp b.toLinearMap) := by
  unfold matrixChartEvaluation
  rw [MvPolynomial.aeval_X]

end BMSZ.Theory.LeviExtension.Effective
