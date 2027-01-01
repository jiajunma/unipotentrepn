import CombUnipotent.AC.SeedLine
import CombUnipotent.AC.SeedLineAction

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- The action on the projection kernel is the label. -/
theorem line_sector (a : Label s) : Sector a.val (line a) := by
  intro g _ x
  rw [line_action a g x]
  first
  | rfl
  | simp

end BMSZ.AC.PacketDescent.Seed
