import CombUnipotent.AC.SeedSectors

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- All labels are either ordinary or twisted. -/
theorem label_exhaustion (a : Label s) : a = ordinary s ∨ a = twisted s := by
  rcases a.property with h | h
  · left
    apply Subtype.ext
    exact h
  · right
    apply Subtype.ext
    exact h

end BMSZ.AC.PacketDescent.Seed
