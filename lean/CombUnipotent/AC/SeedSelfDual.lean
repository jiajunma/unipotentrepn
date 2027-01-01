import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedSquare
import CombUnipotent.AC.SeedCancel

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- At the zero-dimensional classical seed the inverse vacuum is the vacuum. -/
theorem inverse_eq_vacuum (hs : BMSZ.AC.ClassicalCover s) :
    inverseVacuum s = fun g => s.vacuum g := by
  funext g
  calc
    inverseVacuum s g = inverseVacuum s g * 1 := (mul_one _).symm
    _ = inverseVacuum s g * s.vacuum g ^ 2 := by rw [vacuum_square hs g]
    _ = (inverseVacuum s g * s.vacuum g) * s.vacuum g := by
      rw [pow_two, mul_assoc]
    _ = s.vacuum g := by rw [inverseVacuum_cancel (s := s) g, one_mul]

end BMSZ.AC.PacketDescent.Seed
