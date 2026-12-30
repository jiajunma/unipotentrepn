import CombUnipotent.LeviExtension.ChartTensorPoint
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial

/-! # Reading the chart tensor gives the stated finite sum -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Reading the chart tensor gives the stated finite sum. -/
theorem chart_tensor_read (θ : MvPolynomial ι ℂ →+* Ω) (l : Dual ℂ X) :
    read l (chartTensorPoint U b θ) =
      ∑ i, l ((b.symm (Pi.basisFun ℂ ι i)).1 : X) • θ (MvPolynomial.X i) := by
  rw [chartTensorPoint, map_sum]
  exact Finset.sum_congr rfl fun i _ => read_pure l _ _

end BMSZ.Theory.LeviExtension.Effective
