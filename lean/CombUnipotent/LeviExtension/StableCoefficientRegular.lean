import CombUnipotent.LeviExtension.EffectiveOrbit
import CombUnipotent.LeviExtension.RegularPost

/-! # Fixed S coefficients preserve regular functions -/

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

/-- Fixed S coefficients preserve regular functions. -/
theorem stable_coefficient_regular (A : Subalgebra ℂ (G → ℂ)) (N : Type) [AddCommGroup N] [Module ℂ N] [Module S N] [IsScalarTower ℂ S N] (b : S) (f : G → N) (hf : f ∈ regular A N) :
    (fun g ↦ b • f g) ∈ regular A N := by
  simpa using regular_post hf (Algebra.lsmul ℂ ℂ N b)

end BMSZ.Theory.LeviExtension.CompactBase
