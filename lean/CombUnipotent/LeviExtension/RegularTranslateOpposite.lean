import CombUnipotent.LeviExtension.RegularTranslateInverse

/-! # The inverse change of frame is also a left inverse -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- The inverse change of frame is also a left inverse. -/
theorem regular_translate_opposite (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (D : H → End ℂ U) (g : G) (x : covariantModule hE hl D) :
    covariantTranslate hE hs hl D g⁻¹ (covariantTranslate hE hs hl D g x) = x := by
  simpa only [inv_inv] using regular_translate_inverse hE hs hl D g⁻¹ x

end BMSZ.Theory.LeviExtension.CompactBase
