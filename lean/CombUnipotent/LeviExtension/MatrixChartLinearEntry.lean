import CombUnipotent.LeviExtension.MatrixChartRestriction
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The linear matrix chart entry is preserved by evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    {D : Type} [CommRing D] [Algebra ℂ D]

/-- The linear matrix chart entry is preserved by evaluation. -/
theorem matrix_chart_linear_entry (p : X →ₗ[ℂ] ↥U) (hp : p.comp U.subtype = LinearMap.id) (w : Dual ℂ X →ₗ[ℂ] D) (hw : ∀ l : Dual ℂ X, (∀ y : ↥U, l (y : X) = 0) → w l = 0) (z : D) (d : Dual ℂ (↥U × ℂ) →ₗ[ℂ] D) (hd : ∀ L : Dual ℂ (↥U × ℂ), d L = w (L.comp ((LinearMap.inl ℂ ↥U ℂ).comp p)) + L (0, 1) • z) (l : Dual ℂ X) : d (matrixChartEntry U (some l)) = w l := by
  have hL : matrixChartEntry U (some l) (0, 1) = 0 := by
    simp [matrixChartEntry]
  rw [hd (matrixChartEntry U (some l)), hL, zero_smul, add_zero]
  exact matrix_chart_restriction U p hp w hw l

end BMSZ.Theory.LeviExtension.Effective
