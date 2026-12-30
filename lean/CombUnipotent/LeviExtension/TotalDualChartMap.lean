import CombUnipotent.LeviExtension.MatrixChartDescent
import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.LeviExtension.MatrixChartPresentation

/-! # Algebra homomorphisms agreeing on the chart presentation are equal -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {G S : Type} [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Algebra homomorphisms agreeing on the chart presentation are equal. -/
theorem total_dual_chart_map
    (γ : MvPolynomial ι ℂ →ₐ[ℂ] target u c d)
    (hγ : ∀ p : MvPolynomial (Option (Dual ℂ X)) ℂ,
      γ (matrixChartPresentation U b p) =
        MvPolynomial.aeval (totalCoefficient u c d) p)
    (η : MvPolynomial ι ℂ →ₐ[ℂ] target u c d)
    (hη : ∀ p : MvPolynomial (Option (Dual ℂ X)) ℂ,
      η (matrixChartPresentation U b p) =
        MvPolynomial.aeval (totalCoefficient u c d) p) :
    γ = η := by
  apply matrix_chart_descent U b γ η
  intro p
  exact (hγ p).trans (hη p).symm

end BMSZ.Theory.LeviExtension.Effective
