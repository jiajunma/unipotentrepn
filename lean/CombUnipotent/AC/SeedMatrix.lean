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

/-- A matrix on the zero space is zero. -/
theorem matrix_zero (A : Module.End ℂ V) : A = 0 := by
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim _ _

end BMSZ.AC.PacketDescent.Seed
