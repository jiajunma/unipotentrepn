import CombUnipotent.AC.SeedCharacters

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- The projection on a zero-dimensional space is trivial. -/
theorem projection_one (g : G) : s.rep g = 1 := by
  apply LinearEquiv.ext
  intro x
  exact Subsingleton.elim _ _

end BMSZ.AC.PacketDescent.Seed
