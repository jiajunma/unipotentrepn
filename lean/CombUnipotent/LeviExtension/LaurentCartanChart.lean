import CombUnipotent.LeviExtension.LaurentCartanFactor
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Factor the Laurent total coefficient through the Cartan chart -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC LaurentPolynomial
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    (N : Type) [AddCommGroup N] [Module (Poly (middle Q E)) N]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : (↥Q.p × ℂ) ≃ₗ[ℂ] (ι → ℂ))

/-- Factor the Laurent total coefficient through the Cartan chart. -/
theorem laurent_cartan_chart
    {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    (N : Type) [AddCommGroup N] [Module (Poly (middle Q E)) N]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : (↥Q.p × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (hx : Mixed.OnSlice hE.adapted.space N) :
    ∃! γ : MvPolynomial ι ℂ →ₐ[ℂ] laurentRing hE s N,
      ∀ p : MvPolynomial (Option (Coordinate V)) ℂ,
        γ (matrixChartPresentation Q.p b p) =
          MvPolynomial.aeval (totalCoefficient (laurentSymbol hE s N) (T 1) (T (-1))) p := by
  apply total_dual_chart_factor
  intro l hl g
  exact laurent_cartan_entry hE s N hx Q.p (le_refl Q.p) l hl g

end BMSZ.Theory.LeviExtension.Effective
