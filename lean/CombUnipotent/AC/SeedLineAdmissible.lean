import CombUnipotent.AC.SeedLine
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

/-- Finite multiplicities on every compact test space. -/
theorem line_admissible (a : Label s) : Admissible (line a) := by
  intro W _ _ _ t
  haveI : FiniteDimensional ℂ (line a).E := by
    change FiniteDimensional ℂ ℂ
    infer_instance
  infer_instance

end BMSZ.AC.PacketDescent.Seed
