import CombUnipotent.AC.SeedCharacters

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The scalar operators act by the labelled character. -/
theorem scalar_apply (a : Label s) (g : G) (x : ℂ) : scalar a g x = a.val g * x := by
  simp [scalar]

end BMSZ.AC.PacketDescent.Seed
