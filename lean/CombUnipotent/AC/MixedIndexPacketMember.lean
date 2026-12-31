import CombUnipotent.AC.MixedIndexPairs
import CombUnipotent.AC.PacketAdjoin
import CombUnipotent.AC.PacketFiniteFamily
import CombUnipotent.AC.PacketUnique
import CombUnipotent.AC.PacketMember
import CombUnipotent.AC.PacketRepresentative
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.PacketClassSound
import CombUnipotent.AC.PacketRealPositive
import CombUnipotent.AC.MixedIndexSimple
import CombUnipotent.AC.MixedIndexFirstMember
import CombUnipotent.AC.MixedIndexSecondMember

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical ComplexConjugate
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {χ : G → ℂ} {L Ω : Type}

/-- Ideal and sector bounds reduce both membership tests to finiteness on the actual subquotients. -/
theorem mixed_packet_member [Finite L] (F : L → Pair s)
    (R : Pair s → Ω → ℕ) (π : Ω → L)
    (hf : ∀ i, Nontrivial (F i).E)
    (hl : ∀ i, (F i).action.FiniteLength)
    (hi : ∀ i, I ≤ (F i).action.fibre.ann)
    (hc : ∀ i, Sector χ (F i))
    (ha : ∀ i, ∀ U : (F i).action.Parts, ((F i).factor U).action.Irreducible → Admissible ((F i).factor U) ∧ Generated ((F i).factor U))
    (hg : ∀ i, ∀ U : (F i).action.Parts, ((F i).factor U).action.Irreducible → ∀ W : ((F i).part U).action.Parts, (((F i).part U).factor W).action.Irreducible → Admissible (((F i).part U).factor W) ∧ Generated (((F i).part U).factor W))
    (hp : ∀ M : Pair s, Member I χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : Pair s, Member I χ M → Member I χ N → Same M N → ∀ x, R M x = R N x)
    (hr : ∀ i x, R (F i) x = if π x = i then 1 else 0)
    (h1 : ∀ i, ∀ U : (F i).action.Parts, ((F i).factor U).action.Irreducible → ∀ x, R ((F i).factor U) x + R ((F i).part U) x = R (F i) x)
    (h2 : ∀ i, ∀ U : (F i).action.Parts, ((F i).factor U).action.Irreducible → ∀ W : ((F i).part U).action.Parts, (((F i).part U).factor W).action.Irreducible → ∀ x, R (((F i).part U).factor W) x ≤ R ((F i).part U) x)
    (h : ListBound I χ s (Nat.card L)) :
    ∀ i, Member I χ (F i) := by
  apply mixed_simple F R π hf hl
  · intro i U hU
    exact mixed_first_member (F i) U (hi i) (hc i) hU (ha i U hU).1 (ha i U hU).2
  · intro i U hU W hW
    exact mixed_second_member (F i) U W (hi i) (hc i) hW
      (hg i U hU W hW).1 (hg i U hU W hW).2
  · exact hp
  · exact he
  · exact hr
  · exact h1
  · exact h2
  · exact h

end BMSZ.AC.PacketDescent
