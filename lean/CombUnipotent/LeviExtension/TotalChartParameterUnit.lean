import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.TotalParameterUnit
import CombUnipotent.LeviExtension.TransverseRingPoint

/-! # The chart parameter at none is a unit -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {G S : Type} [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- The chart parameter at none is a unit. -/
theorem total_chart_parameter_unit (γ : MvPolynomial ι ℂ →ₐ[ℂ] target u c d) (hγ : ∀ p : MvPolynomial (Option (Dual ℂ X)) ℂ, γ (matrixChartPresentation U b p) = MvPolynomial.aeval (totalCoefficient u c d) p) (hcd : c * d = 1) : IsUnit (γ (matrixChartPolynomial b (matrixChartEntry U (none : Option (Dual ℂ X))))) := by
  rw [← matrix_chart_parameter_map U b (none : Option (Dual ℂ X)), hγ]
  exact total_parameter_unit u c d hcd

end BMSZ.Theory.LeviExtension.Effective
