import CombUnipotent.LeviExtension.CovariantTranslateMem

/-! # The action of a change of frame on regular covariants -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Pull a section back by left multiplication by the given element.
The change of frame acting on functions uses its inverse. -/
def covariantTranslate (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (D : H → End ℂ U) (g : G) :
    End ℂ (covariantModule hE hl D) where
  toFun x := ⟨_, covariant_translate_mem hE hs hl D x.prop g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BMSZ.Theory.LeviExtension.CompactBase
