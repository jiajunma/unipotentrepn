import CombUnipotent.AC.SeedCharacters

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- Multiplicativity of the inverse vacuum. -/
theorem inverseVacuum_mul (g h : G) : inverseVacuum s (g * h) = inverseVacuum s g * inverseVacuum s h := by
  show s.vacuum (g * h)⁻¹ = s.vacuum g⁻¹ * s.vacuum h⁻¹
  rw [mul_inv_rev, map_mul, mul_comm]

end BMSZ.AC.PacketDescent.Seed
