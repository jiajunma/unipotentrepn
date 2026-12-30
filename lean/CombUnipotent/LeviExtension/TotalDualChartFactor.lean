import CombUnipotent.LeviExtension.TotalDualChart
import CombUnipotent.LeviExtension.TotalDualChartMap
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Factor the total coefficient evaluation and prove uniqueness from matrix-chart generators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {G S : Type} [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Factor the total coefficient evaluation and prove uniqueness from matrix-chart generators. -/
theorem total_dual_chart_factor
    {X ι : Type} [AddCommGroup X] [Module ℂ X]
    (U : Submodule ℂ X) [Fintype ι] [DecidableEq ι]
    (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {G S : Type} [CommRing S] [Algebra ℂ S]
    [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)
    (hu : ∀ l : Dual ℂ X, (∀ x : ↥U, l (x : X) = 0) → ∀ g : G, read l (u g) = 0) :
    ∃! γ : MvPolynomial ι ℂ →ₐ[ℂ] target u c d,
      ∀ p : MvPolynomial (Option (Dual ℂ X)) ℂ,
        γ (matrixChartPresentation U b p) =
          MvPolynomial.aeval (totalCoefficient u c d) p := by
  obtain ⟨γ₀, hγ₀⟩ :=
    total_dual_chart (U := U) (b := b) (u := u) (c := c) (d := d) hu
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ hγ
  exact total_dual_chart_map (U := U) (b := b) (u := u) (c := c) (d := d) γ hγ γ₀ hγ₀

end BMSZ.Theory.LeviExtension.Effective
