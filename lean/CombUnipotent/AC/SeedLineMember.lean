import CombUnipotent.AC.SeedLine
import CombUnipotent.AC.SeedLineSimple
import CombUnipotent.AC.SeedLineAdmissible
import CombUnipotent.AC.SeedLineGenerated
import CombUnipotent.AC.SeedLineSector

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- The genuine and ordinary lines satisfy all packet tests. -/
theorem line_member (a : Label s) : Member ⊥ a.val (line a) := by
  exact ⟨line_simple a, line_admissible a, line_generated a, bot_le, line_sector a⟩

end BMSZ.AC.PacketDescent.Seed
