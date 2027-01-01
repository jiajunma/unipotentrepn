import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.AugmentInvariant

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- Compact simplicity is the exact irreducibility test at zero differential. -/
theorem irreducible_iff (M : Pair s) (hz : M.action.D = 0) :
    M.action.Irreducible ↔ CompactSimple M := by
  constructor
  · rintro ⟨hN, h⟩
    exact ⟨hN, fun U hU => h U ((invariant_iff M hz U).mpr hU)⟩
  · rintro ⟨hN, h⟩
    exact ⟨hN, fun U hU => h U ((invariant_iff M hz U).mp hU)⟩

end BMSZ.AC.PacketDescent.Augmentation
