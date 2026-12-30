import CombUnipotent.LeviExtension.LaurentCartanImage
import CombUnipotent.LeviExtension.TotalChartGenerator
import CombUnipotent.LeviExtension.LaurentCartanAction
import CombUnipotent.LeviExtension.TotalChartParameterUnit

/-! # Evaluate the Laurent factorization on each polynomial chart variable -/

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

/-- Evaluate the Laurent factorization on each polynomial chart variable. -/
theorem laurent_cartan_coefficient :
    ∀ j : Option (Module.Dual ℂ (End ℂ V)),
      laurentCartanAction hE s N U b hx hU
          (matrixChartPolynomial b (matrixChartEntry U j)) =
        totalCoefficient (laurentSymbol hE s N) (T 1) (T (-1)) j := by
  intro j
  refine total_chart_generator U b (laurentSymbol hE s N) (T 1) (T (-1))
    (laurentCartanAction hE s N U b hx hU) ?_ j
  intro p
  exact (laurent_cartan_factor hE s N U b hx hU).exists.choose_spec p

end BMSZ.Theory.LeviExtension.Effective
