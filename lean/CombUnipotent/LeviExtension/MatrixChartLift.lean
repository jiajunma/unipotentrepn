import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.MatrixChartLinearSum
import CombUnipotent.LeviExtension.MatrixChartScalar
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The presentation maps the specified generator combination to the polynomial of the combined entry -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))

/-- The presentation maps the specified generator combination to the polynomial of the combined entry. -/
theorem matrix_chart_lift (l : Dual ℂ X) (a : ℂ) :
    matrixChartPresentation U b (MvPolynomial.X (some l) + MvPolynomial.C a * MvPolynomial.X none) =
      matrixChartPolynomial b (matrixChartEntry U (some l) + a • matrixChartEntry U none) := by
  have hC : matrixChartPresentation U b (MvPolynomial.C a) = MvPolynomial.C a := by
    simp [matrixChartPresentation]
  rw [map_add, map_mul, hC,
    matrix_chart_parameter_map U b (some l),
    matrix_chart_parameter_map U b none,
    ← matrix_chart_scalar b, ← matrix_chart_linear_sum b]

end BMSZ.Theory.LeviExtension.Effective
