import CombUnipotent.LeviExtension.ChartTensorEntries
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.ChartTensorPoint

/-! # Chart tensor point equality is detected by every readout -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Chart tensor point equality is detected by every readout. -/
theorem chart_tensor_identify [FiniteDimensional ℂ X]
    (θ : MvPolynomial ι ℂ →+* Ω)
    (hθ : ∀ z : ℂ, θ (MvPolynomial.C z) = algebraMap ℂ Ω z)
    (x : Ω ⊗[ℂ] X) :
    chartTensorPoint U b θ = x ↔
      ∀ l : Dual ℂ X,
        θ (matrixChartPolynomial b (matrixChartEntry U (some l))) = read l x := by
  have he : ∀ l : Dual ℂ X,
      θ (matrixChartPolynomial b (matrixChartEntry U (some l))) =
        read l (chartTensorPoint U b θ) :=
    chart_tensor_entries U b θ hθ
  constructor
  · intro hx l
    calc
      θ (matrixChartPolynomial b (matrixChartEntry U (some l))) =
          read l (chartTensorPoint U b θ) := he l
      _ = read l x := by rw [hx]
  · intro h
    apply read_ext
    intro l
    calc
      read l (chartTensorPoint U b θ) =
          θ (matrixChartPolynomial b (matrixChartEntry U (some l))) := (he l).symm
      _ = read l x := h l

end BMSZ.Theory.LeviExtension.Effective
