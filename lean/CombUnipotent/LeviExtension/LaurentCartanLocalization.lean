import CombUnipotent.LeviExtension.LaurentCartanExtension
import CombUnipotent.LeviExtension.LaurentCartanAction
import CombUnipotent.LeviExtension.TotalChartParameterUnit
import CombUnipotent.LeviExtension.TotalChartGenerator
import CombUnipotent.LeviExtension.PolynomialChartModule

/-! # The two ring homomorphisms agree by localization extensionality -/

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

/-- The two ring homomorphisms agree by localization extensionality. -/
theorem laurent_cartan_localization
    (hu : IsUnit ((laurentCartanAction hE s N U b hx hU) (matrixChartPolynomial b (matrixChartEntry U none))))
    (η : C →+* laurentRing hE s N)
    (hη : ∀ a : MvPolynomial ι ℂ, η (algebraMap (MvPolynomial ι ℂ) C a) = (laurentCartanAction hE s N U b hx hU) a) :
    η = IsLocalization.Away.lift (S := C) (g := (laurentCartanAction hE s N U b hx hU).toRingHom) (matrixChartPolynomial b (matrixChartEntry U none)) hu := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (matrixChartPolynomial b (matrixChartEntry U none)))
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply]
  rw [hη a]
  exact (laurent_cartan_extension (hE := hE) (s := s) (N := N) (U := U)
    (b := b) (hx := hx) (hU := hU) hu a).symm

end BMSZ.Theory.LeviExtension.Effective
