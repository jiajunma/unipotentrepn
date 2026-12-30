import CombUnipotent.LeviExtension.LaurentCartanAction
import CombUnipotent.LeviExtension.PolynomialChartModule
import CombUnipotent.LeviExtension.TotalChartParameterUnit
import CombUnipotent.LeviExtension.TotalChartGenerator

/-! # The polynomial chart module theorem supplies the localization scalar tower -/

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
    {C : Type} [CommRing C] [Algebra (MvPolynomial ι ℂ) C]
    [IsLocalization.Away (matrixChartPolynomial b (matrixChartEntry U none)) C]

/-- The polynomial chart module theorem supplies the localization scalar tower. -/
theorem laurent_cartan_algebra
    (hu : IsUnit ((laurentCartanAction hE s N U b hx hU) (matrixChartPolynomial b (matrixChartEntry U none))))
    (M : Type) [AddCommGroup M] [Module (laurentRing hE s N) M] :
    letI : Module (MvPolynomial ι ℂ) M := Module.compHom M (laurentCartanAction hE s N U b hx hU).toRingHom
    letI : Module C M := Module.compHom M (IsLocalization.Away.lift (S := C) (g := (laurentCartanAction hE s N U b hx hU).toRingHom) (matrixChartPolynomial b (matrixChartEntry U none)) hu)
    IsScalarTower (MvPolynomial ι ℂ) C M := by
  letI : Module (MvPolynomial ι ℂ) M :=
    Module.compHom M (laurentCartanAction hE s N U b hx hU).toRingHom
  letI : Module C M :=
    Module.compHom M
      (IsLocalization.Away.lift (S := C)
        (g := (laurentCartanAction hE s N U b hx hU).toRingHom)
        (matrixChartPolynomial b (matrixChartEntry U none)) hu)
  exact polynomial_chart_module (C := C) (N := M)
    (laurentCartanAction hE s N U b hx hU).toRingHom
    (matrixChartPolynomial b (matrixChartEntry U none)) hu

end BMSZ.Theory.LeviExtension.Effective
