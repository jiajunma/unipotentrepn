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

/-- The sum of the finite fibre sizes is the size of the family. -/
theorem sum_fibre_card (f : A → T) [Fintype T] : (∑ t : T, Nat.card {i : A // f i = t}) = Nat.card A := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  letI : ∀ t : T, Fintype {i : A // f i = t} :=
    fun t => Fintype.ofFinite _
  calc
    (∑ t : T, Nat.card {i : A // f i = t})
        = ∑ t : T, Fintype.card {i : A // f i = t} := by
          simp only [Nat.card_eq_fintype_card]
    _ = Fintype.card (Σ t : T, {i : A // f i = t}) :=
          (Fintype.card_sigma).symm
    _ = Fintype.card A :=
          Fintype.card_congr (Equiv.sigmaFiberEquiv f)
    _ = Nat.card A := Nat.card_eq_fintype_card.symm

end BMSZ.AC.PacketDescent
