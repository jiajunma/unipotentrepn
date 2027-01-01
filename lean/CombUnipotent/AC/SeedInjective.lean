import CombUnipotent.AC.SeedLine
import CombUnipotent.AC.SeedSectorUnique
import CombUnipotent.AC.SeedLineSector
import CombUnipotent.AC.SeedLineSimple

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- The full compact line distinguishes exactly the characters. -/
theorem line_same_iff (a b : Label s) :
    Same (line a) (line b) ↔ a = b := by
  constructor
  · intro h
    apply Subtype.ext
    exact sector_unique (line b) (line_simple b).1
      (sector_of_same h (line_sector a)) (line_sector b)
  · rintro rfl
    exact same_refl

end BMSZ.AC.PacketDescent.Seed
