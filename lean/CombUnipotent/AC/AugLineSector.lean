import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugLineModel
import CombUnipotent.AC.AugLineK

attribute [local implicit_reducible] BMSZ.AC.PacketDescent.Augmentation.line

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- The line has precisely the required action on the projection kernel. -/
theorem line_sector (a : Label s χ) : Sector χ (line a) := by
  intro g hg x
  rw [line_action a g x, a.property.2.2 g hg, smul_eq_mul]

end BMSZ.AC.PacketDescent.Augmentation
