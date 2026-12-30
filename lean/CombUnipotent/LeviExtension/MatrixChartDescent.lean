import CombUnipotent.LeviExtension.MatrixChartSurjective
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The chart presentation is surjective and the given agreement therefore extends -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {D : Type} [CommRing D] [Algebra ℂ D]

/-- The chart presentation is surjective and the given agreement therefore extends. -/
theorem matrix_chart_descent (γ η : MvPolynomial ι ℂ →ₐ[ℂ] D) (h : ∀ p, γ (matrixChartPresentation U b p) = η (matrixChartPresentation U b p)) : γ = η := by
  apply DFunLike.ext
  intro Q
  obtain ⟨R, hR⟩ := matrix_chart_surjective U b Q
  rw [← hR]
  exact h R

end BMSZ.Theory.LeviExtension.Effective
