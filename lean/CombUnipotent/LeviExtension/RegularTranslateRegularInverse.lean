import CombUnipotent.LeviExtension.CovariantTranslateRegular
import CombUnipotent.LeviExtension.RegularVectorInverse

/-! # The inverse translation family is regular as a family of covariants -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- The inverse translation family is regular as a family of covariants. -/
theorem regular_translate_regular_inverse (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (D : H → End ℂ U) (x : covariantModule hE hl D) :
    (fun g ↦ covariantTranslate hE hs hl D g⁻¹ x) ∈
      regular (CoverRing.ring s) (covariantModule hE hl D) := by
  let F := covariantModule hE hl D
  letI : AddCommGroup ↥F := F.addCommGroup
  letI : Module ℂ ↥F := F.module'
  exact regular_vector_inverse hs (covariant_translate_regular hE hs hl D x)

end BMSZ.Theory.LeviExtension.CompactBase
