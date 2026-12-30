import CombUnipotent.LeviExtension.CovariantTranslate
import CombUnipotent.LeviExtension.CovariantTranslateFamily
import CombUnipotent.LeviExtension.RegularDescent

/-! # The translate varies regularly in the space of covariants -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- The translate varies regularly in the space of covariants. -/
theorem covariant_translate_regular (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (D : H → End ℂ U) (x : covariantModule hE hl D) :
    (fun g ↦ covariantTranslate hE hs hl D g x) ∈
      regular (CoverRing.ring s) (covariantModule hE hl D) := by
  apply regular_descent ((covariantModule hE hl D).subtype.restrictScalars ℂ)
    (fun _ _ h ↦ Subtype.ext h)
  exact covariant_translate_family hs x.prop.1

end BMSZ.Theory.LeviExtension.CompactBase
