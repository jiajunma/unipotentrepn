import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.TransverseRingPoint
import CombUnipotent.LeviExtension.TotalParameterUnit

/-! # Constants commute through the matrix chart presentation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Constants commute through the matrix chart presentation. -/
theorem total_chart_constant_value
    (θ : MvPolynomial ι ℂ →+* Ω)
    (hℂ : ∀ z : ℂ, θ (MvPolynomial.C z) = algebraMap ℂ Ω z) :
    ∀ z : ℂ, θ ((matrixChartPresentation U b) (MvPolynomial.C z : MvPolynomial (Option (Dual ℂ X)) ℂ)) = algebraMap ℂ Ω z := by
  intro z
  have hπ : (matrixChartPresentation U b) (MvPolynomial.C z) = MvPolynomial.C z := by
    simpa only [MvPolynomial.algebraMap_eq] using (matrixChartPresentation U b).commutes z
  rw [hπ, hℂ z]

end BMSZ.Theory.LeviExtension.Effective
