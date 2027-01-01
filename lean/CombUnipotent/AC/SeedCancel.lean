import CombUnipotent.AC.SeedCharacters

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The vacuum cancels its inverse. -/
theorem inverseVacuum_cancel (g : G) : inverseVacuum s g * s.vacuum g = 1 := by
  change s.vacuum g⁻¹ * s.vacuum g = 1
  rw [← map_mul, inv_mul_cancel, map_one]

end BMSZ.AC.PacketDescent.Seed
