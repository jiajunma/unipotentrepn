import CombUnipotent.AC.SeedSectors

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- The class of a scalar line detects its full label. -/
theorem classOf_injective : Function.Injective (classOf (s := s)) := by
  intro a b h
  apply Subtype.ext
  exact congrArg Sigma.fst h

end BMSZ.AC.PacketDescent.Seed
