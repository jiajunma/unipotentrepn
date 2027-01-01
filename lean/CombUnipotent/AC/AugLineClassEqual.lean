import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugLineModel
import CombUnipotent.AC.AugLineClass

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- An isomorphism to a member identifies its quotient class. -/
theorem classOf_eq (M : Pair s) (hm : Member (ideal Q) χ M) (a : Label s χ) (h : Same (line a) M) : classOf a = toClass (ideal Q) χ M hm := by
  exact Quot.sound h

end BMSZ.AC.PacketDescent.Augmentation
