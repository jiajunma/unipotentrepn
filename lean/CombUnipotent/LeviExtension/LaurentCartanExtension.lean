import CombUnipotent.LeviExtension.LaurentCartanAction
import CombUnipotent.LeviExtension.PolynomialChartScalar
import CombUnipotent.LeviExtension.TotalChartParameterUnit
import CombUnipotent.LeviExtension.TotalChartGenerator
import CombUnipotent.LeviExtension.PolynomialChartModule

/-! # The canonical localization lift agrees with the original Cartan action -/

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

/-- The canonical localization lift agrees with the original Cartan action -/
theorem laurent_cartan_extension
    (hu : IsUnit (laurentCartanAction hE s N U b hx hU (matrixChartPolynomial b (matrixChartEntry U none)))) :
    ∀ a : MvPolynomial ι ℂ,
      (IsLocalization.Away.lift (S := C) (g := (laurentCartanAction hE s N U b hx hU).toRingHom)
        (matrixChartPolynomial b (matrixChartEntry U none)) hu) (algebraMap (MvPolynomial ι ℂ) C a) =
        laurentCartanAction hE s N U b hx hU a := by
  intro a
  simpa using
    (IsLocalization.Away.lift_eq (S := C)
      (g := (laurentCartanAction hE s N U b hx hU).toRingHom)
      (matrixChartPolynomial b (matrixChartEntry U none)) hu a)

end BMSZ.Theory.LeviExtension.Effective
