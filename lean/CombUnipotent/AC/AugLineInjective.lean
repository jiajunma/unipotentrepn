import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugLineModel
import CombUnipotent.AC.AugLineClass
import CombUnipotent.AC.AugLineSame
import CombUnipotent.AC.AugLineMember

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V}

/-- Isomorphism classes distinguish the labels in a fixed sector. -/
theorem classOf_injective (s : Cover G Q) (χ : G → ℂ) : Function.Injective (classOf (s := s) (χ := χ)) := by
  intro a b h
  exact (line_same_iff a b).mp (class_exact (line_member a) (line_member b) h)

end BMSZ.AC.PacketDescent.Augmentation
