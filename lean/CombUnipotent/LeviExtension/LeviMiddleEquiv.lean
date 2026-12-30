import CombUnipotent.LeviExtension.WittMiddleRestriction
import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.MiddleLiftSection
import CombUnipotent.LeviExtension.RegularInverseLift
import CombUnipotent.LeviExtension.RegularVectorRestriction
import CombUnipotent.LeviExtension.GeometricConjugationRegular
import CombUnipotent.LeviExtension.RegularPost

/-! # Levi elements restrict simultaneously to equivalences of the middle subspace -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}


/-- Levi elements restrict simultaneously to equivalences of the middle subspace. -/
theorem levi_middle_equiv (hl : H ≤ levi s E) : ∃ r : H → (middle Q E ≃ₗ[ℂ] middle Q E), ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x := by
  choose r hr using (fun h : H => witt_middle_restriction (s := s) h.val (hl h.property))
  exact ⟨r, hr⟩

end BMSZ.Theory.LeviExtension.CompactBase
