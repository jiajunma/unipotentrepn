import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketCapacity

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

/-- The corrected sign budget is bounded by the actual target fibre. -/
theorem card_le_from_capacity {A B : Type} [Finite A] [Finite B] (ht : a + b = 2 * ((m : ℤ) + 1)) (h : Nat.card A ≤ choices a * choices (b - (if r then 1 else 0))) (hc : capacity m r a b ≤ Nat.card B) : Nat.card A ≤ Nat.card B := by
  rw [← orthogonal_tail_capacity m r a b ht] at h
  exact h.trans hc

end BMSZ.AC.PacketDescent
