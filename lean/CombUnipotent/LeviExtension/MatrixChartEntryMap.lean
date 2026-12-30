import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The chart variable evaluates to the restricted functional -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))

/-- The chart variable evaluates to the restricted functional. -/
theorem matrix_chart_entry_map (l : Dual ℂ X) (y : ↥U × ℂ) :
    MvPolynomial.aeval (b y) (matrixChartPresentation U b (MvPolynomial.X (some l))) = l (y.1 : X) := by
  rw [matrix_chart_parameter_map U b, matrix_chart_entry_eval b]
  rfl

end BMSZ.Theory.LeviExtension.Effective
