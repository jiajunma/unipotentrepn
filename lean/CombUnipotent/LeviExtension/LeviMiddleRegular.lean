import CombUnipotent.LeviExtension.LeviMiddleConjugation
import CombUnipotent.LeviExtension.RegularVectorRestriction
import CombUnipotent.LeviExtension.GeometricConjugationRegular
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.WittMiddleRestriction
import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.MiddleLiftSection
import CombUnipotent.LeviExtension.RegularInverseLift

/-! # Regularity of middle conjugation follows by restricting full-group conjugation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}


/-- Regularity of middle conjugation follows by restricting full-group conjugation. -/
theorem levi_middle_regular (hE : Isotropic Q E) (hl : H ≤ levi s E)
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x) :
    ∀ y : End ℂ (middle Q E),
      (fun h : H ↦ (r h).conj.toLinearMap y) ∈
        regular (leviRing s H) (End ℂ (middle Q E)) := by
  intro y
  have hF := geometric_conjugation_regular s (middleLift hE y)
  have hreg :
      (fun h : H ↦ middleLiftCompression hE
        ((s.rep h.val).conj.toLinearMap (middleLift hE y))) ∈
        regular (leviRing s H) (End ℂ (middle Q E)) := by
    exact regular_post (regular_vector_restriction H hF) (middleLiftCompression hE)
  simpa only [levi_middle_conjugation hE hl r hr] using hreg

end BMSZ.Theory.LeviExtension.CompactBase
