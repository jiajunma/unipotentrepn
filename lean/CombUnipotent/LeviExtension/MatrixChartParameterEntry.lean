import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.MatrixChartEvaluation
import CombUnipotent.Orbit.Eigenflag.LinearModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The none entry pairs trivially with q and evaluates to one at (0,1) -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    {D : Type} [CommRing D] [Algebra ℂ D]

/-- The none entry pairs trivially with q and evaluates to one at (0,1). -/
theorem matrix_chart_parameter_entry
    (p : X →ₗ[ℂ] ↥U)
    (w : Dual ℂ X →ₗ[ℂ] D)
    (z : D)
    (d : Dual ℂ (↥U × ℂ) →ₗ[ℂ] D)
    (hd : ∀ L : Dual ℂ (↥U × ℂ),
      d L = w (L.comp ((LinearMap.inl ℂ ↥U ℂ).comp p)) + L (0, 1) • z) :
    d (matrixChartEntry U none) = z := by
  have hzero :
      (LinearMap.snd ℂ ↥U ℂ).comp ((LinearMap.inl ℂ ↥U ℂ).comp p) = 0 := by
    ext x
    simp
  change d (LinearMap.snd ℂ ↥U ℂ) = z
  rw [hd, hzero, map_zero]
  simp

end BMSZ.Theory.LeviExtension.Effective
