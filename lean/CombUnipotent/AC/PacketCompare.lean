import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketFibres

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

/-- A uniform comparison of individual fibres bounds the entire finite family. -/
theorem fibre_card_le (f : A → T) (g : B → T) (h : ∀ t, Nat.card {i : A // f i = t} ≤ Nat.card {j : B // g j = t}) : Nat.card A ≤ Nat.card B := by
  classical
  letI : Fintype T := Fintype.ofFinite T
  rw [← sum_fibre_card f, ← sum_fibre_card g]
  exact Finset.sum_le_sum fun t _ => h t

end BMSZ.AC.PacketDescent
