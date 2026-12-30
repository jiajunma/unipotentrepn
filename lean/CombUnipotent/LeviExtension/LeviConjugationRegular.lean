import CombUnipotent.LeviExtension.LeviInverseCoefficient
import CombUnipotent.LeviExtension.LeviMiddleRegular
import CombUnipotent.LeviExtension.WittMiddleRestriction
import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.MiddleLiftSection
import CombUnipotent.LeviExtension.RegularInverseLift
import CombUnipotent.LeviExtension.RegularVectorRestriction
import CombUnipotent.LeviExtension.GeometricConjugationRegular
import CombUnipotent.LeviExtension.RegularPost

/-! # Regularity of the inverse conjugation function follows by group inversion -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}


/-- Regularity of the inverse conjugation function follows by group inversion. -/
theorem levi_conjugation_regular
    (hE : Isotropic Q E) (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x) :
    ∀ y : End ℂ (middle Q E),
      (fun h : H ↦ (r h⁻¹).conj.toLinearMap y) ∈
        regular (leviRing s H) (End ℂ (middle Q E)) := by
  intro y
  simpa only using
    (levi_inverse_coefficient hs (levi_middle_regular hE hl r hr y))

end BMSZ.Theory.LeviExtension.CompactBase
