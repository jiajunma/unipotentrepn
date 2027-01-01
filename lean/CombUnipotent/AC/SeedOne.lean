import CombUnipotent.AC.SeedCharacters

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The labels take the value one at the identity. -/
theorem label_one (a : Label s) : a.val 1 = 1 := by
  rcases a.property with h | h
  · simp [h]
  · simp [h, inverseVacuum]

end BMSZ.AC.PacketDescent.Seed
