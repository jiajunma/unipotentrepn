import CombUnipotent.AC.SeedSectors
import CombUnipotent.AC.SeedTotalInj
import CombUnipotent.AC.SeedTotalSurj

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- The full class map is a bijection over the zero ideal. -/
theorem classOf_bijective : Function.Bijective (classOf (s := s)) := by
  exact ⟨classOf_injective, classOf_surjective⟩

end BMSZ.AC.PacketDescent.Seed
