import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugLineModel
import CombUnipotent.AC.AugLineClass
import CombUnipotent.AC.AugLineClassMember

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V}

/-- The labels cover the actual packet quotient when the compact images commute. -/
theorem classOf_surjective (s : Cover G Q) (χ : G → ℂ) (hc : ∀ M : Pair s, Member (ideal Q) χ M → Commuting M) : Function.Surjective (classOf (s := s) (χ := χ)) := by
  intro y
  refine Quot.inductionOn y ?_
  intro z
  rcases z with ⟨M, hm⟩
  obtain ⟨a, ha⟩ := classOf_rep M hm (hc M hm)
  exact ⟨a, ha⟩

end BMSZ.AC.PacketDescent.Augmentation
