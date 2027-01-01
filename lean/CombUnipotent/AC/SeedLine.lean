import CombUnipotent.AC.SeedAction

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- Realize the specified scalar operators on the complex line. -/
def line (a : Label s) : Pair s where
  E := ℂ
  action := Classical.choose (exists_action a)

end BMSZ.AC.PacketDescent.Seed
