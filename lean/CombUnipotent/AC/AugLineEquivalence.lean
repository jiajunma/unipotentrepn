import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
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

/-- The classification equivalence sends every label to its specified line class. -/
theorem classification_equiv (s : Cover G Q) (χ : G → ℂ) (hc : ∀ M : Pair s, Member (ideal Q) χ M → Commuting M) : ∃ e : Label s χ ≃ PacketClass (ideal Q) χ s, ∀ a, e a = classOf a := by
  refine ⟨Equiv.ofBijective (classOf (s := s) (χ := χ)) (classification s χ hc), ?_⟩
  intro a
  rfl

end BMSZ.AC.PacketDescent.Augmentation
