import CombUnipotent.AC.GeometricRanks
import CombUnipotent.AC.OrbitBoundRankCore
import CombUnipotent.AC.OrbitBoundBounded
import CombUnipotent.AC.DetectionTrivialCycle
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.AC.MixedIndexClassicalSimple
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.GeometricVanish
import CombUnipotent.AC.GeometricRecover

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct
open BMSZ.Theory BMSZ.Theory.Annihilator BMSZ.Theory.TypeAPacket Counting.Continuation
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} {s : Cover G Q} [FiniteDimensional ℂ V]
    {xs : DualPart} {χ : G → ℂ} {L : Type}
    {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
    {ι : Type} {D : Central.Extension (UniversalEnvelopingAlgebra ℂ (matrixLie Q)) ι}
    {ψ : Character (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}

/-- A nonzero weak cycle of an actual class has a positive natural coordinate. -/
theorem geometric_some (y : Classes (orbitBundles (dualCover s) xs))
    (hy : y ∈ actual (orbitBundles (dualCover s) xs))
    (hn : complexRank (orbitBundles (dualCover s) xs) y ≠ 0) :
    ∃ x : (orbitRanks Q xs).points,
      0 < rankNumber (orbitRank (dualCover s) x y) := by
  by_contra h
  apply hn
  apply geometric_vanish y hy
  intro x
  have hx : rankNumber (orbitRank (dualCover s) x y) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    exact h ⟨x, hpos⟩
  rw [← geometric_recover y hy x, hx, Nat.cast_zero]

end BMSZ.AC.PacketDescent
