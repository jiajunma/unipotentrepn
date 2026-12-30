import CombUnipotent.LeviExtension.LaurentCartanImage
import CombUnipotent.LeviExtension.TotalChartParameterUnit
import CombUnipotent.LeviExtension.LaurentCartanAction
import CombUnipotent.LeviExtension.TotalChartGenerator

/-! # The Laurent Cartan parameter is a unit -/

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

/-- The Laurent Cartan parameter is a unit. -/
theorem laurent_cartan_parameter :
    IsUnit ((laurentCartanAction hE s N U b hx hU) (matrixChartPolynomial b (matrixChartEntry U none))) := by
  refine total_chart_parameter_unit U b (laurentSymbol hE s N) (T 1) (T (-1))
    (laurentCartanAction hE s N U b hx hU) ?_ ?_
  · intro p
    exact laurent_cartan_image (hE := hE) (s := s) (N := N) (U := U)
      (b := b) (hx := hx) (hU := hU) (p := p)
  · rw [← T_add, add_neg_cancel, T_zero]

end BMSZ.Theory.LeviExtension.Effective
