import CombUnipotent.AC.SeedSectors

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The two choices are distinct when the inverse vacuum is nontrivial. -/
theorem sheets_injective (h : inverseVacuum s ≠ (1 : G → ℂ)) : Function.Injective (sheetLabel s) := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · exfalso
    apply h
    exact (congrArg Subtype.val hab).symm
  · exfalso
    apply h
    exact congrArg Subtype.val hab
  · rfl

end BMSZ.AC.PacketDescent.Seed
