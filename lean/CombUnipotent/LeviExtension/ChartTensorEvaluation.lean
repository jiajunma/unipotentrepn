import CombUnipotent.LeviExtension.MatrixChartPolynomial
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.ChartTensorPoint

/-! # Evaluate matrix-chart polynomials by termwise ring-homomorphism application -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Evaluate matrix-chart polynomials by termwise ring-homomorphism application. -/
theorem chart_tensor_evaluation (θ : MvPolynomial ι ℂ →+* Ω)
    (hθ : ∀ z : ℂ, θ (MvPolynomial.C z) = algebraMap ℂ Ω z) (L : Dual ℂ (↥U × ℂ)) :
    θ (matrixChartPolynomial b L) = ∑ i, L (b.symm (Pi.basisFun ℂ ι i)) • θ (MvPolynomial.X i) := by
  simp only [matrixChartPolynomial, map_sum, map_mul, hθ, Algebra.smul_def]

end BMSZ.Theory.LeviExtension.Effective
