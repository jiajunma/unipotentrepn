import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugmentScalar
import CombUnipotent.AC.AugLineModel

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- The compact action on the chosen line remembers every character value. -/
theorem line_action (a : Label s χ) (g : G) (x : ℂ) : (line a).action.K g x = a.val g * x := by
  have hK : (line a).action.K = scalar a.val :=
    (Classical.choose_spec (exists_line_action a)).1
  rw [hK]
  exact scalar_apply a.val g x

end BMSZ.AC.PacketDescent.Augmentation
