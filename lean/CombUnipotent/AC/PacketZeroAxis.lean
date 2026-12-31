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

variable {p m s₀ u d : ℤ} {ε : Bool}

/-- At a vanishing sign bound the contributing and dense ranks coincide. -/
theorem zero_axis_ranks (hw : 0 ≤ p - 2 * m + s₀) (hs : s₀ ≤ u) (hd : s₀ = u → p - 2 * m + s₀ = 0 → d = s₀) (ha : p - 2 * m + u = 0) : s₀ = u ∧ d = s₀ ∧ p - 2 * m + d = 0 := by
  have h1 : p - 2 * m + s₀ = 0 := by omega
  have h2 : s₀ = u := by omega
  have h3 : d = s₀ := hd h2 h1
  exact ⟨h2, h3, by omega⟩

end BMSZ.AC.PacketDescent
