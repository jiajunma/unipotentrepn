import CombUnipotent.LeviExtension.ChartTensorIdentify
import CombUnipotent.LeviExtension.ChartTensorEntries
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.ChartTensorPoint

/-! # Readings identify the chart tensor point with polynomial evaluations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Readings identify the chart tensor point with polynomial evaluations. -/
theorem chart_tensor_ext [FiniteDimensional ℂ X] (θ : MvPolynomial ι ℂ →+* Ω) (hθ : ∀ z : ℂ, θ (MvPolynomial.C z) = algebraMap ℂ Ω z) (η : MvPolynomial ι ℂ →+* Ω) (hη : ∀ z : ℂ, η (MvPolynomial.C z) = algebraMap ℂ Ω z) : chartTensorPoint U b θ = chartTensorPoint U b η ↔ ∀ l : Dual ℂ X, θ (matrixChartPolynomial b (matrixChartEntry U (some l))) = η (matrixChartPolynomial b (matrixChartEntry U (some l))) := by
  constructor
  · intro h l
    calc
      θ (matrixChartPolynomial b (matrixChartEntry U (some l))) =
          read l (chartTensorPoint U b θ) :=
        chart_tensor_entries U b θ hθ l
      _ = read l (chartTensorPoint U b η) := by rw [h]
      _ = η (matrixChartPolynomial b (matrixChartEntry U (some l))) :=
        (chart_tensor_entries U b η hη l).symm
  · intro h
    apply read_ext
    intro l
    calc
      read l (chartTensorPoint U b θ) =
          θ (matrixChartPolynomial b (matrixChartEntry U (some l))) :=
        (chart_tensor_entries U b θ hθ l).symm
      _ = η (matrixChartPolynomial b (matrixChartEntry U (some l))) := h l
      _ = read l (chartTensorPoint U b η) :=
        chart_tensor_entries U b η hη l

end BMSZ.Theory.LeviExtension.Effective
