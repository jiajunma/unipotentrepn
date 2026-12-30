import CombUnipotent.LeviExtension.LaurentCartanFactor

/-! # The Laurent matrix action on the ambient polynomial chart -/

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

/-- The Laurent matrix action on the ambient polynomial chart. -/
def laurentCartanAction (hx : Mixed.OnSlice hE.adapted.space N) (hU : Q.p ≤ U) :
    MvPolynomial ι ℂ →ₐ[ℂ] laurentRing hE s N :=
  (laurent_cartan_factor hE s N U b hx hU).exists.choose

end BMSZ.Theory.LeviExtension.Effective
