import CombUnipotent.LeviExtension.LeviInverseCoefficient
import CombUnipotent.LeviExtension.WittMiddleRestriction
import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.MiddleLiftSection
import CombUnipotent.LeviExtension.RegularInverseLift
import CombUnipotent.LeviExtension.RegularVectorRestriction
import CombUnipotent.LeviExtension.GeometricConjugationRegular
import CombUnipotent.LeviExtension.RegularPost

/-! # Regularity is preserved by inversion of the group argument -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}


/-- Regularity is preserved by inversion of the group argument. -/
theorem levi_operator_regular (hs : ClassicalCover s) {N : Type} [AddCommGroup N] [Module ℂ N]
    (ρ : H →* End ℂ N)
    (hρ : ∀ n, (fun h ↦ ρ h n) ∈ regular (leviRing s H) N) :
    ∀ n, (fun h : H ↦ ρ h⁻¹ n) ∈ regular (leviRing s H) N := by
  intro n
  simpa using (levi_inverse_coefficient hs (hρ n))

end BMSZ.Theory.LeviExtension.CompactBase
