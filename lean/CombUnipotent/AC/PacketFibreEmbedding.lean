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

variable {T A B : Type} [Finite T] [Finite A] [Finite B]

/-- A finite cardinal inequality gives an actual injection. -/
theorem embedding_of_nat_card_le (h : Nat.card A ≤ Nat.card B) : Nonempty (A ↪ B) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype B := Fintype.ofFinite B
  have h' : Fintype.card A ≤ Fintype.card B := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact h
  exact ⟨((Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb h')).trans
    (Fintype.equivFin B).symm.toEmbedding⟩

end BMSZ.AC.PacketDescent
