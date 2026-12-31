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

variable {m : ℕ} {r : Bool} {a b : ℤ}

/-- The two determinant bits embed the fibre into the product of the sign choices. -/
theorem bit_card_le {A : Type} [Finite A] (x : A → Fin (choices a)) (y : A → Fin (choices b)) (h : ∀ i j, x i = x j → y i = y j → i = j) : Nat.card A ≤ choices a * choices b := by
  classical
  have hf : Function.Injective (fun i => (x i, y i)) := by
    intro i j hij
    exact h i j (congrArg Prod.fst hij) (congrArg Prod.snd hij)
  have hc := Nat.card_le_card_of_injective (fun i => (x i, y i)) hf
  simpa using hc

end BMSZ.AC.PacketDescent
