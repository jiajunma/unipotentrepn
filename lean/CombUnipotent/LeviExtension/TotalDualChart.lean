import CombUnipotent.LeviExtension.TotalDualProjection
import CombUnipotent.LeviExtension.MatrixChartFactor
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Factor the total coefficient assignment through the matrix chart -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {G S : Type} [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Factor the total coefficient assignment through the matrix chart. -/
theorem total_dual_chart
    (hu : ∀ l : Dual ℂ X, (∀ x : ↥U, l (x : X) = 0) → ∀ g : G, read l (u g) = 0) :
    ∃ γ : MvPolynomial ι ℂ →ₐ[ℂ] target u c d,
      ∀ p : MvPolynomial (Option (Dual ℂ X)) ℂ,
        γ (matrixChartPresentation U b p) =
          MvPolynomial.aeval (totalCoefficient u c d) p := by
  obtain ⟨w, hw, hw₀⟩ :=
    total_dual_projection (U := U) (u := u) (c := c) (d := d) (hu := hu)
  exact matrix_chart_factor U b w hw₀
    (totalCoefficient u c d (none : Option (Dual ℂ X)))
    (totalCoefficient u c d) rfl hw

end BMSZ.Theory.LeviExtension.Effective
