import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open Orbit Counting Quaternionic SignatureCounts

variable {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {χ : G → ℂ}
variable {xs : DualPart} {k : Analysis.Kind} {z : Orbit.Signs}

/-- Separated labels yield the list inequality without assuming a finite packet. -/
theorem list_bound_of_label_injections
    (h : ∀ (m : ℕ) (X : Fin m → Pair s), (∀ i, Member I χ (X i)) →
      (∀ i j, Same (X i) (X j) → i = j) → Nonempty (Fin m ↪ Labels xs k z)) :
    ListBound I χ s (Nat.card (Labels xs k z)) := by
  intro m X hX hsep
  classical
  obtain ⟨e⟩ := h m X hX hsep
  letI : Fintype (Labels xs k z) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin m) ≤ Fintype.card (Labels xs k z) :=
    Fintype.card_le_of_injective e e.injective
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hcard

end BMSZ.AC.PacketDescent
