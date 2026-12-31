import CombUnipotent.AC.MixedIndexPairs
import CombUnipotent.AC.PacketAdjoin
import CombUnipotent.AC.PacketFiniteFamily
import CombUnipotent.AC.PacketUnique
import CombUnipotent.AC.PacketMember
import CombUnipotent.AC.PacketRepresentative
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.PacketClassSound
import CombUnipotent.AC.PacketRealPositive
import CombUnipotent.AC.MixedIndexSecondFactor
import CombUnipotent.AC.MixedIndexNoSecond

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

/-- A second simple factor would duplicate a detected coefficient. -/
theorem mixed_zero [Finite L] (F : L → Pair s)
    (R : Pair s → Ω → ℕ) (π : Ω → L)
    (U : ∀ i, (F i).action.Parts)
    (hl : ∀ i, (F i).action.FiniteLength)
    (hm : ∀ i, Member I χ ((F i).factor (U i)))
    (hk : ∀ i, ∀ W : ((F i).part (U i)).action.Parts, (((F i).part (U i)).factor W).action.Irreducible → Member I χ (((F i).part (U i)).factor W))
    (hp : ∀ M : Pair s, Member I χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : Pair s, Member I χ M → Member I χ N → Same M N → ∀ x, R M x = R N x)
    (hr : ∀ i x, R ((F i).factor (U i)) x + R ((F i).part (U i)) x = if π x = i then 1 else 0)
    (ht : ∀ i, ∀ W : ((F i).part (U i)).action.Parts, (((F i).part (U i)).factor W).action.Irreducible → ∀ x, R (((F i).part (U i)).factor W) x ≤ R ((F i).part (U i)) x)
    (h : ListBound I χ s (Nat.card L)) :
    ∀ i, Subsingleton ((F i).part (U i)).E := by
  classical
  let D : L → Pair s := fun j => (F j).factor (U j)
  have hb : ∀ j x, R (D j) x ≤ if π x = j then 1 else 0 := by
    intro j x
    exact (Nat.le_add_right _ _).trans (hr j x).le
  intro i
  rcases subsingleton_or_nontrivial ((F i).part (U i)).E with hs | hn
  · exact hs
  · obtain ⟨W, hW⟩ := mixed_second_factor (F i) (U i) (hl i) hn
    have hMW := hk i W hW
    have htW := ht i W hW
    have hd : ∀ x, R (D i) x + R (((F i).part (U i)).factor W) x ≤ if π x = i then 1 else 0 := by
      intro x
      have hsum := Nat.add_le_add_left (htW x) (R ((F i).factor (U i)) x)
      exact hsum.trans (hr i x).le
    exact False.elim (mixed_no_second D R π hm hp he hb h i _ hMW hd)

end BMSZ.AC.PacketDescent
