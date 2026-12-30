import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The submodule inclusion admits a linear retraction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    {D : Type} [CommRing D] [Algebra ℂ D]

/-- The submodule inclusion admits a linear retraction. -/
theorem matrix_chart_section : ∃ p : X →ₗ[ℂ] ↥U, p.comp U.subtype = LinearMap.id := by
  exact LinearMap.exists_leftInverse_of_injective U.subtype U.ker_subtype

end BMSZ.Theory.LeviExtension.Effective
