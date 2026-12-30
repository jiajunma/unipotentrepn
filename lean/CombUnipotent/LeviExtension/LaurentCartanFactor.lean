import CombUnipotent.LeviExtension.TotalDualChartFactor
import CombUnipotent.LeviExtension.LaurentCartanEntry
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # The Laurent total coefficient factors uniquely through the chart U -/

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
    (U : Submodule ℂ (End ℂ V)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))

/-- The Laurent total coefficient factors uniquely through the chart U. -/
theorem laurent_cartan_factor (hx : Mixed.OnSlice hE.adapted.space N) (hU : Q.p ≤ U) :
    ∃! γ : MvPolynomial ι ℂ →ₐ[ℂ] laurentRing hE s N,
      ∀ p : MvPolynomial (Option (Module.Dual ℂ (End ℂ V))) ℂ,
        γ ((matrixChartPresentation U b) p) =
          MvPolynomial.aeval
            (totalCoefficient (laurentSymbol hE s N) (T 1) (T (-1))) p := by
  refine total_dual_chart_factor U b (laurentSymbol hE s N) (T 1) (T (-1)) ?_
  intro l hl g
  exact laurent_cartan_entry (hE := hE) (s := s) (N := N) hx U hU l hl g

end BMSZ.Theory.LeviExtension.Effective
