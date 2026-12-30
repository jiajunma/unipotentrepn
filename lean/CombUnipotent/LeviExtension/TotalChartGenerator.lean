import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.LeviExtension.TransverseRingPoint
import CombUnipotent.LeviExtension.TotalParameterUnit

/-! # Evaluate the factorization at each chart variable -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {G S : Type} [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Evaluate the factorization at each chart variable. -/
theorem total_chart_generator (γ : MvPolynomial ι ℂ →ₐ[ℂ] target u c d) (hγ : ∀ p : MvPolynomial (Option (Dual ℂ X)) ℂ, γ (matrixChartPresentation U b p) = MvPolynomial.aeval (totalCoefficient u c d) p) : ∀ j : Option (Dual ℂ X), γ (matrixChartPolynomial b (matrixChartEntry U j)) = totalCoefficient u c d j := by
  intro j
  rw [← matrix_chart_parameter_map U b j, hγ (MvPolynomial.X j), MvPolynomial.aeval_X]

end BMSZ.Theory.LeviExtension.Effective
