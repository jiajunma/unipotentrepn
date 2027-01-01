import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugmentMember
import CombUnipotent.AC.AugmentCommute
import CombUnipotent.AC.AugLineModel
import CombUnipotent.AC.AugLineClass
import CombUnipotent.AC.AugLineClassify

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V}

/-- A test on the projection kernel suffices for the character classification. -/
theorem classification_of_commutators (s : Cover G Q) (χ : G → ℂ) (ht : TrivialCommutators s χ) : Function.Bijective (classOf (s := s) (χ := χ)) := by
  apply classification s χ
  intro M hM
  exact commuting_of_sector M ((member_iff M).mp hM).2.2.2 ht

end BMSZ.AC.PacketDescent.Augmentation
