import CombUnipotent.LeviExtension.MatrixChartSection
import CombUnipotent.LeviExtension.MatrixChartLinearMap
import CombUnipotent.LeviExtension.MatrixChartLinearEntry
import CombUnipotent.LeviExtension.MatrixChartParameterEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The map d has the required values on all matrix entries -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    {D : Type} [CommRing D] [Algebra ℂ D]

/-- The map d has the required values on all matrix entries. -/
theorem matrix_chart_entries
    (w : Dual ℂ X →ₗ[ℂ] D)
    (hw : ∀ l : Dual ℂ X, (∀ y : ↥U, l (y : X) = 0) → w l = 0)
    (z : D) (f : Option (Dual ℂ X) → D) (hz : f none = z)
    (hf : ∀ l : Dual ℂ X, f (some l) = w l) :
    ∃ d : Dual ℂ (↥U × ℂ) →ₗ[ℂ] D, ∀ j, d (matrixChartEntry U j) = f j := by
  obtain ⟨p, hp⟩ := matrix_chart_section U
  obtain ⟨d, hd⟩ := matrix_chart_linear_map U p w z
  refine ⟨d, fun j ↦ ?_⟩
  cases j with
  | none =>
      exact (matrix_chart_parameter_entry U p w z d hd).trans hz.symm
  | some l =>
      exact (matrix_chart_linear_entry U p hp w hw z d hd l).trans (hf l).symm

end BMSZ.Theory.LeviExtension.Effective
