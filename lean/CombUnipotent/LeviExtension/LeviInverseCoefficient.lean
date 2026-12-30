import CombUnipotent.LeviExtension.RegularInverseLift
import CombUnipotent.LeviExtension.RegularVectorRestriction
import CombUnipotent.LeviExtension.WittMiddleRestriction
import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.MiddleLiftSection
import CombUnipotent.LeviExtension.GeometricConjugationRegular
import CombUnipotent.LeviExtension.RegularPost

/-! # Inverse regularity follows by lifting and restricting -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}


/-- Inverse regularity follows by lifting and restricting. -/
theorem levi_inverse_coefficient (hs : ClassicalCover s) {U : Type} [AddCommGroup U] [Module ℂ U] {u : H → U} (hu : u ∈ regular (leviRing s H) U) : (fun h : H ↦ u h⁻¹) ∈ regular (leviRing s H) U := by
  obtain ⟨v, hv, huv⟩ := regular_inverse_lift hs hu
  have hfun : (fun h : H ↦ v (h : G)) = (fun h : H ↦ u h⁻¹) := by
    funext h
    exact huv h
  rw [← hfun]
  exact regular_vector_restriction H hv

end BMSZ.Theory.LeviExtension.CompactBase
