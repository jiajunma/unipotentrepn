import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketZeroAxis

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

variable {p m s₀ u d : ℤ} {ε : Bool}

/-- The determinant value lies in the sign budget at one block. -/
theorem determinant_bit_bound
    (hw : 0 ≤ p - 2 * m + s₀) (hs : s₀ ≤ u)
    (hd : s₀ = u → p - 2 * m + s₀ = 0 → d = s₀)
    (he : p - 2 * m + d = 0 → ε = false) :
    ε.toNat < choices (p - 2 * m + u) := by
  have hnonneg : 0 ≤ p - 2 * m + u := by omega
  by_cases hzero : p - 2 * m + u = 0
  · obtain ⟨hsu, hds, hpd⟩ := zero_axis_ranks hw hs hd hzero
    have hε : ε = false := he hpd
    subst hε
    simp [choices, hzero]
  · have hnotlt : ¬ p - 2 * m + u < 0 := by omega
    cases ε <;> simp [choices, hnotlt, hzero]

end BMSZ.AC.PacketDescent
