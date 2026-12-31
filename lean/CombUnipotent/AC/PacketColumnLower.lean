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
variable {B : Type} [Finite B]

/-- Reconstructing labels from the allowed columns gives a lower bound on a fibre. -/
theorem column_capacity_le
    (f : Tails m r (a.toNat, b.toNat) × Bool → B)
    (hf : 0 ≤ a → 0 ≤ b → Function.Injective f) :
    capacity m r a b ≤ Nat.card B := by
  unfold capacity
  split_ifs with h
  · exact Nat.zero_le _
  · simp only [not_or, not_lt] at h
    exact Nat.card_le_card_of_injective f (hf h.1 h.2)

end BMSZ.AC.PacketDescent
