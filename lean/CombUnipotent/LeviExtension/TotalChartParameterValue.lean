import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.TransverseRingPoint
import CombUnipotent.LeviExtension.TotalParameterUnit

/-! # The none parameter value follows from hc -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- The none parameter value follows from hc. -/
theorem total_chart_parameter_value (θ : MvPolynomial ι ℂ →+* Ω) (c₀ : Ω)
    (hc : θ (matrixChartPolynomial b (matrixChartEntry U none)) = c₀) :
    θ ((matrixChartPresentation U b) (MvPolynomial.X none)) = c₀ := by
  rw [matrix_chart_parameter_map U b none]
  exact hc

end BMSZ.Theory.LeviExtension.Effective
