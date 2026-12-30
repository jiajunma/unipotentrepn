import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel

/-! # The presentation evaluates each generator to its prescribed polynomial -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))

/-- The presentation evaluates each generator to its prescribed polynomial. -/
theorem matrix_chart_parameter_map (j : Option (Dual ℂ X)) :
    matrixChartPresentation U b (MvPolynomial.X j) =
      matrixChartPolynomial b (matrixChartEntry U j) := by
  unfold matrixChartPresentation
  rw [MvPolynomial.aeval_X]

end BMSZ.Theory.LeviExtension.Effective
