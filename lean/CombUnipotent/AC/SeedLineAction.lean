import CombUnipotent.AC.SeedLine
import CombUnipotent.AC.SeedAction
import CombUnipotent.AC.SeedScalar

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- The compact group acts by the specified scalar on the chosen line. -/
theorem line_action (a : Label s) (g : G) (x : ℂ) :
    (line a).action.K g x = a.val g * x := by
  have h : (line a).action.K g = scalar a g :=
    (Classical.choose_spec (exists_action a)).1 g
  rw [h]
  exact scalar_apply a g x

end BMSZ.AC.PacketDescent.Seed
