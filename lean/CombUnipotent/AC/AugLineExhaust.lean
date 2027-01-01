import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugmentMember
import CombUnipotent.AC.AugmentCharacter
import CombUnipotent.AC.AugLineModel
import CombUnipotent.AC.AugLineFits
import CombUnipotent.AC.AugLineIdentify

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- Each commuting member is realized by a tested character. -/
theorem exists_label (M : Pair s) (hm : Member (ideal Q) χ M) (hc : Commuting M) : ∃ a : Label s χ, Same (line a) M := by
  obtain ⟨hD, hfd, hs, _⟩ := (member_iff M).mp hm
  obtain ⟨φ, hφ⟩ := exists_character M hfd hs hc
  let a : Label s χ := ⟨φ, character_tests M hm φ hφ⟩
  refine ⟨a, ?_⟩
  exact same_of_scalar M hD hs a hφ

end BMSZ.AC.PacketDescent.Augmentation
