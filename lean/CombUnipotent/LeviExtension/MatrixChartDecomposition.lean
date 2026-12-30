import CombUnipotent.LeviExtension.MatrixChartExtension
import CombUnipotent.LeviExtension.MatrixChartComponents
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Extend the first-component restriction and correct by the second coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)

/-- Extend the first-component restriction and correct by the second coordinate. -/
theorem matrix_chart_decomposition (L : Dual ℂ (↥U × ℂ)) :
    ∃ (l : Dual ℂ X) (a : ℂ), L = matrixChartEntry U (some l) + a • matrixChartEntry U none := by
  obtain ⟨l, hl⟩ := matrix_chart_extension U L
  refine ⟨l, L (0, 1), ?_⟩
  exact matrix_chart_components U L l hl

end BMSZ.Theory.LeviExtension.Effective
