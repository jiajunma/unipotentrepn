import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Construct the required linear map by precomposition, evaluation, and addition -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    {D : Type} [CommRing D] [Algebra ℂ D]

/-- Construct the required linear map by precomposition, evaluation, and addition. -/
theorem matrix_chart_linear_map (p : X →ₗ[ℂ] ↥U) (w : Dual ℂ X →ₗ[ℂ] D) (z : D) :
    ∃ d : Dual ℂ (↥U × ℂ) →ₗ[ℂ] D,
      ∀ L : Dual ℂ (↥U × ℂ),
        d L = w (L.comp ((LinearMap.inl ℂ ↥U ℂ).comp p)) + L (0, 1) • z := by
  let q : X →ₗ[ℂ] (↥U × ℂ) := (LinearMap.inl ℂ ↥U ℂ).comp p
  refine ⟨w.comp q.dualMap + ((Module.Dual.eval ℂ (↥U × ℂ)) (0, 1)).smulRight z, ?_⟩
  intro L
  simp [q]
  rfl

end BMSZ.Theory.LeviExtension.Effective
