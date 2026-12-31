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

/-- At the shifted axis only one second bit can occur. -/
theorem balanced_axis_bit (q m u d s₀ : ℤ) (ε : Bool) (ha : q - 2 * m + u = 1) (hw : 0 ≤ q - 2 * m + s₀) (hs : s₀ ≤ u - 1) (hd : s₀ = u - 1 → q - 2 * m + s₀ = 0 → d = s₀) (he : q - 2 * m + d = 0 → ε = false) : ε = false := by
  have hz := zero_axis_ranks (p := q) (u := u - 1) hw hs hd (by omega)
  exact he hz.2.2

end BMSZ.AC.PacketDescent
