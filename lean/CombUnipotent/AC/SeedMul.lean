import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedInverseMul

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- Each label is multiplicative on the full compact group. -/
theorem label_mul (a : Label s) (g h : G) : a.val (g * h) = a.val g * a.val h := by
  rcases a.property with ha | ha
  · rw [ha]
    simp
  · rw [ha]
    exact inverseVacuum_mul (s := s) g h

end BMSZ.AC.PacketDescent.Seed
