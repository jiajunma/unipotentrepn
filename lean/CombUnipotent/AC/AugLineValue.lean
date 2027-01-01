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

/-- A compact intertwiner identifies the character actions on its value at one. -/
theorem line_intertwiner_value (a b : Label s χ) (e : (line a).E ≃ₗ[ℂ] (line b).E) (he : HC.Respects (line a).action (line b).action e.toLinearMap) (g : G) :
    a.val g • e (1 : ℂ) = b.val g • e (1 : ℂ) := by
  have h := he.compact g (1 : ℂ)
  simp only [line_action] at h
  change e (a.val g • (1 : ℂ)) = b.val g • e (1 : ℂ) at h
  rwa [map_smul] at h

end BMSZ.AC.PacketDescent.Augmentation
