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

/-- A negative exponent excludes a nonempty family. -/
theorem empty_of_negative_capacity (m : ℕ) (r : Bool) (h : Nat.card A ≤ capacity m r a b) (hn : a < 0 ∨ b < 0) : IsEmpty A := by
  have hcap : capacity m r a b = 0 := by
    simp [capacity, hn]
  rw [hcap] at h
  refine ⟨fun x => ?_⟩
  letI : Nonempty A := ⟨x⟩
  have hpos : 0 < Nat.card A := Nat.card_pos
  omega

end BMSZ.AC.PacketDescent
