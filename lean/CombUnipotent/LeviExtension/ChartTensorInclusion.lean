import CombUnipotent.LeviExtension.ChartTensorPoint
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial

/-! # The tensor sum of the subtype coordinates gives the desired witness -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

/-- The tensor sum of the subtype coordinates gives the desired witness. -/
theorem chart_tensor_inclusion {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X) [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ)) {Ω : Type} [Field Ω] [Algebra ℂ Ω] (θ : MvPolynomial ι ℂ →+* Ω) : ∃ y : Ω ⊗[ℂ] ↥U, (U.subtype.lTensor Ω) y = chartTensorPoint U b θ := by
  refine ⟨∑ i, θ (MvPolynomial.X i) ⊗ₜ[ℂ] (b.symm (Pi.basisFun ℂ ι i)).1, ?_⟩
  rw [map_sum]
  simp only [LinearMap.lTensor_tmul]
  rfl

end BMSZ.Theory.LeviExtension.Effective
