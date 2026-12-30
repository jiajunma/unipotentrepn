import CombUnipotent.LeviExtension.LaurentCartanAction
import CombUnipotent.LeviExtension.TotalChartParameterUnit
import CombUnipotent.LeviExtension.TotalChartGenerator

/-! # The chosen Laurent action has the required presentation values -/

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
    (hx : Mixed.OnSlice hE.adapted.space N) (hU : Q.p ≤ U)

/-- The chosen Laurent action has the required presentation values. -/
theorem laurent_cartan_image
    (p : MvPolynomial (Option (Module.Dual ℂ (End ℂ V))) ℂ) :
    laurentCartanAction hE s N U b hx hU ((matrixChartPresentation U b) p) =
      MvPolynomial.aeval (totalCoefficient (laurentSymbol hE s N) (T 1) (T (-1))) p := by
  unfold laurentCartanAction
  exact (laurent_cartan_factor hE s N U b hx hU).exists.choose_spec p

end BMSZ.Theory.LeviExtension.Effective
