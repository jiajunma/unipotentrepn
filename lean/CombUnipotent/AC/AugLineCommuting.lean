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

/-- The full compact image on a character line commutes. -/
theorem line_commuting (a : Label s χ) : Commuting (line a) := by
  intro g h
  change (line a).action.K g * (line a).action.K h =
    (line a).action.K h * (line a).action.K g
  apply LinearMap.ext
  intro z
  change (line a).action.K g ((line a).action.K h z) =
    (line a).action.K h ((line a).action.K g z)
  rw [line_action a g ((line a).action.K h z),
    line_action a h z,
    line_action a h ((line a).action.K g z),
    line_action a g z]
  ring

end BMSZ.AC.PacketDescent.Augmentation
