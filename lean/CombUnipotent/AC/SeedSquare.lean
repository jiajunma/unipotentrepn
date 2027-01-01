import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedProjection

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- The actual classical vacuum has square one at every group element. -/
theorem vacuum_square (hs : BMSZ.AC.ClassicalCover s) (g : G) : s.vacuum g ^ 2 = 1 := by
  obtain ⟨p, hp⟩ := hs.square
  have hg := hp g
  have h1 := hp 1
  rw [projection_one (s := s) g] at hg
  rw [projection_one (s := s) (1 : G), map_one, one_pow] at h1
  exact hg.symm.trans h1

end BMSZ.AC.PacketDescent.Seed
