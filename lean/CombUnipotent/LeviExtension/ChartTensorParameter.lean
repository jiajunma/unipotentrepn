import CombUnipotent.LeviExtension.ChartTensorEvaluation
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.ChartTensorPoint

/-! # Evaluate the last-projection chart polynomial under θ -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Evaluate the last-projection chart polynomial under θ -/
theorem chart_tensor_parameter (θ : MvPolynomial ι ℂ →+* Ω)
    (hθ : ∀ z : ℂ, θ (MvPolynomial.C z) = algebraMap ℂ Ω z) :
    θ (matrixChartPolynomial b (matrixChartEntry U none)) =
      ∑ i, (b.symm (Pi.basisFun ℂ ι i)).2 • θ (MvPolynomial.X i) := by
  rw [chart_tensor_evaluation (U := U) (b := b) θ hθ]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply congrArg (fun z : ℂ => z • θ (MvPolynomial.X i))
  simp [matrixChartEntry]

end BMSZ.Theory.LeviExtension.Effective
