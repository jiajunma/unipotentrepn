import CombUnipotent.LeviExtension.ChartTensorEvaluation
import CombUnipotent.LeviExtension.ChartTensorRead
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.ChartTensorPoint

/-! # Evaluate the matrix-chart polynomial and read the tensor point coefficientwise -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

/-- Evaluate the matrix-chart polynomial and read the tensor point coefficientwise. -/
theorem chart_tensor_entries {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (θ : MvPolynomial ι ℂ →+* Ω)
    (hθ : ∀ z : ℂ, θ (MvPolynomial.C z) = algebraMap ℂ Ω z) :
    ∀ l : Dual ℂ X, θ (matrixChartPolynomial b (matrixChartEntry U (some l))) =
      read l (chartTensorPoint U b θ) := by
  intro l
  exact (chart_tensor_evaluation U b θ hθ
    (matrixChartEntry U (some l))).trans (chart_tensor_read U b θ l).symm

end BMSZ.Theory.LeviExtension.Effective
