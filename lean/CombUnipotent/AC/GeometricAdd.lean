import CombUnipotent.AC.GeometricRanks
import CombUnipotent.AC.OrbitBoundRankCore
import CombUnipotent.AC.OrbitBoundBounded
import CombUnipotent.AC.DetectionTrivialCycle
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.AC.MixedIndexClassicalSimple
import CombUnipotent.Homogeneous.PositiveClasses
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

/-- Natural orbit readings add on actual bundle classes. -/
theorem geometric_add (y z : Classes (orbitBundles (dualCover s) xs))
    (hy : y ∈ actual (orbitBundles (dualCover s) xs))
    (hz : z ∈ actual (orbitBundles (dualCover s) xs))
    (x : (orbitRanks Q xs).points) :
    rankNumber (orbitRank (dualCover s) x (y + z)) =
      rankNumber (orbitRank (dualCover s) x y) +
        rankNumber (orbitRank (dualCover s) x z) := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_add, geometric_recover (y + z) (actual_add hy hz) x,
    geometric_recover y hy x, geometric_recover z hz x, map_add]

end BMSZ.AC.PacketDescent
