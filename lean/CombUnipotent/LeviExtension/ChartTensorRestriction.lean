import CombUnipotent.LeviExtension.ChartTensorRead
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.ChartTensorPoint

/-! # An annihilating form reads the chart tensor point as zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- An annihilating form reads the chart tensor point as zero. -/
theorem chart_tensor_restriction (θ : MvPolynomial ι ℂ →+* Ω) (l : Dual ℂ X)
    (hl : ∀ y : ↥U, l (y : X) = 0) :
    read l (chartTensorPoint U b θ) = 0 := by
  rw [chart_tensor_read]
  apply Finset.sum_eq_zero
  intro i hi
  rw [hl (b.symm (Pi.basisFun ℂ ι i)).1]
  simp

end BMSZ.Theory.LeviExtension.Effective
