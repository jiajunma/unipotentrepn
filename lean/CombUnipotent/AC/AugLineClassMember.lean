import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugLineModel
import CombUnipotent.AC.AugLineClass
import CombUnipotent.AC.AugLineClassEqual
import CombUnipotent.AC.AugLineExhaust

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- The class of a commuting member is attained. -/
theorem classOf_rep (M : Pair s) (hm : Member (ideal Q) χ M) (hc : Commuting M) :
    ∃ a : Label s χ, classOf a = toClass (ideal Q) χ M hm := by
  obtain ⟨a, ha⟩ := exists_label M hm hc
  exact ⟨a, classOf_eq M hm a ha⟩

end BMSZ.AC.PacketDescent.Augmentation
