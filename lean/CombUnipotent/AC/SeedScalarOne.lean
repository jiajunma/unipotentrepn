import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedOne

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The identity acts trivially on each line. -/
theorem scalar_one (a : Label s) : scalar a 1 = 1 := by
  simp only [scalar, label_one a, one_smul]

end BMSZ.AC.PacketDescent.Seed
