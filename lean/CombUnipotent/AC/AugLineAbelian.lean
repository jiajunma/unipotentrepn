import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugmentAbelian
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

/-- The classification applies to every abelian covering group. -/
theorem classification_of_abelian (s : Cover G Q) (χ : G → ℂ) (ha : ∀ g h : G, g * h = h * g) : Function.Bijective (classOf (s := s) (χ := χ)) := by
  exact classification s χ fun M _ => commuting_of_abelian M ha

end BMSZ.AC.PacketDescent.Augmentation
