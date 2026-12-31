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

variable {A : Type} [Finite A] {a b : ℤ}

/-- Legal columns supply all required places in a target fibre. -/
theorem reconstruction_bound {B : Type} [Finite B] (m : ℕ) (r : Bool)
    (h : 0 ≤ a → 0 ≤ b → Nonempty ((Tails m r (a.toNat, b.toNat) × Bool) ↪ B)) :
    capacity m r a b ≤ Nat.card B := by
  classical
  unfold capacity
  split_ifs with hab
  · exact Nat.zero_le _
  · have ha : 0 ≤ a := by omega
    have hb : 0 ≤ b := by omega
    obtain ⟨e⟩ := h ha hb
    exact Nat.card_le_card_of_injective e e.injective

end BMSZ.AC.PacketDescent
