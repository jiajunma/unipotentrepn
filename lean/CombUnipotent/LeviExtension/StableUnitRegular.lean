import CombUnipotent.LeviExtension.EffectiveOrbit
import CombUnipotent.LeviExtension.StableCoefficientOrbit
import CombUnipotent.LeviExtension.StableCoefficientAction

/-! # Every total Witt coefficient acts regularly -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

open Analysis.SectionTen.Moment OrbitFibre
open scoped TensorProduct
variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    (s : Cover G Q) {H : Subgroup G}
    {S : Type} [CommRing S] [Algebra ℂ S]

/-- Every total Witt coefficient acts regularly. -/
theorem stable_unit_regular {N : Type} [AddCommGroup N] [Module ℂ N] [Module S N] [IsScalarTower ℂ S N]
    (φ : Poly (middle Q E) →ₐ[ℂ] S) (c : S) (l : Coordinate V)
    (f : G → N) (hf : f ∈ regular (CoverRing.ring s) N) :
    (fun g ↦ read l (wittSymbol hE s φ c g) • f g) ∈ regular (CoverRing.ring s) N := by
  have h := stable_coefficient_action (CoverRing.ring s) N
    (fun k ↦ (s.rep k).conjAlgEquiv ℂ) l
    (fun y ↦ stable_coefficient_orbit (s := s) l y)
    (c • ((1 : S) ⊗ₜ[ℂ] grading hE) +
      (middleLift hE).lTensor S (matrixAt φ)) f hf
  simpa only [wittSymbol, symbol] using h

end BMSZ.Theory.LeviExtension.CompactBase
