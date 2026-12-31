import CombUnipotent.AC.GeometricRanks
import CombUnipotent.AC.OrbitBoundRankCore
import CombUnipotent.AC.OrbitBoundBounded
import CombUnipotent.AC.DetectionTrivialCycle
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.AC.MixedIndexClassicalSimple
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.GeometricCoordinate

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

/-- Actual classes have natural orbit coordinates. -/
theorem geometric_integral
    (y : Classes (orbitBundles (dualCover s) xs))
    (hy : y ∈ actual (orbitBundles (dualCover s) xs))
    (x : (orbitRanks Q xs).points) :
    ∃ n : ℕ, orbitRank (dualCover s) x y = (n : ℂ) := by
  obtain ⟨a, ha, rfl⟩ := hy
  have hm : 0 ≤ (orbitBundles (dualCover s) xs).weak a x :=
    ((orbitBundles (dualCover s) xs).weak_effective ha).1 x
  refine ⟨((orbitBundles (dualCover s) xs).weak a x).toNat, ?_⟩
  rw [geometric_coordinate]
  have h : ((((orbitBundles (dualCover s) xs).weak a x).toNat : ℤ)) =
      (orbitBundles (dualCover s) xs).weak a x := Int.toNat_of_nonneg hm
  simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℂ)) h.symm

end BMSZ.AC.PacketDescent
