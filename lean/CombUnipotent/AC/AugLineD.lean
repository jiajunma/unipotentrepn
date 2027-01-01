import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugLineModel

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- The infinitesimal action on a label line is zero. -/
theorem line_lie (a : Label s χ) : (line a).action.D = 0 := by
  exact (Classical.choose_spec (exists_line_action a)).2

end BMSZ.AC.PacketDescent.Augmentation
