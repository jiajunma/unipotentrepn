import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Evaluate the second-projection chart polynomial at a chart point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))

/-- Evaluate the second-projection chart polynomial at a chart point. -/
theorem matrix_chart_parameter (y : ↥U × ℂ) :
    MvPolynomial.aeval (b y) (matrixChartPresentation U b (MvPolynomial.X none)) = y.2 := by
  rw [matrix_chart_parameter_map U b, matrix_chart_entry_eval b]
  rfl

end BMSZ.Theory.LeviExtension.Effective
