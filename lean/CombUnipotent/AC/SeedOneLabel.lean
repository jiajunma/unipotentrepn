import CombUnipotent.AC.SeedSectors

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- Trivial vacuum leaves only the ordinary label. -/
theorem only_ordinary (h : inverseVacuum s = 1) (a : Label s) : a = ordinary s := by
  apply Subtype.ext
  rcases a.property with ha | ha
  · exact ha
  · exact ha.trans h

end BMSZ.AC.PacketDescent.Seed
