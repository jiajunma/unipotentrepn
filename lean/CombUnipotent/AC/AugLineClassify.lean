import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugLineModel
import CombUnipotent.AC.AugLineClass
import CombUnipotent.AC.AugLineInjective
import CombUnipotent.AC.AugLineSurject

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V}

/-- Tested lines classify all members with commuting compact images in a fixed sector. -/
theorem classification (s : Cover G Q) (χ : G → ℂ) (hc : ∀ M : Pair s, Member (ideal Q) χ M → Commuting M) : Function.Bijective (classOf (s := s) (χ := χ)) := by
  exact ⟨classOf_injective s χ, classOf_surjective s χ hc⟩

end BMSZ.AC.PacketDescent.Augmentation
