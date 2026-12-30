import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Extend the restriction of L from U to X -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)

/-- Extend the restriction of L from U to X. -/
theorem matrix_chart_extension (L : Dual ℂ (↥U × ℂ)) :
    ∃ l : Dual ℂ X, l.comp U.subtype = L.comp (LinearMap.inl ℂ ↥U ℂ) := by
  exact LinearMap.exists_extend (p := U) (L.comp (LinearMap.inl ℂ ↥U ℂ))

end BMSZ.Theory.LeviExtension.Effective
