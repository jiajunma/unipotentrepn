import CombUnipotent.AC.PacketForms
import CombUnipotent.AC.PacketEquiv

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open scoped ComplexConjugate
open Orbit Counting Quaternionic

variable {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {χ : G → ℂ}
variable {xs : DualPart} {k : Analysis.Kind} {z : Orbit.Signs}
  (f : Labels xs k z → Pair s)

/-- The conditional count includes the independent determinant choices. -/
theorem good_packet_card
    (hm : ∀ i, Member I χ (f i))
    (hf : ∀ i j, Same (f i) (f j) → i = j)
    (h : ListBound I χ s (Nat.card (Labels xs k z)))
    (ho : OrbitInput xs (root k)) :
    Nat.card (PacketClass I χ s) = twists xs k * goodCount xs k z := by
  obtain ⟨e, he⟩ := good_packet_equiv f hm hf h
  exact (Nat.card_congr e).symm.trans (Construction.card_labels ho z)

end BMSZ.AC.PacketDescent
