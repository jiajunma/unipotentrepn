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

/-- Vanishing of all orbit coordinates kills the full weak cycle of an actual class. -/
theorem geometric_vanish (y : Classes (orbitBundles (dualCover s) xs)) (hy : y ∈ actual (orbitBundles (dualCover s) xs)) (hz : ∀ x : (orbitRanks Q xs).points, orbitRank (dualCover s) x y = 0) : complexRank (orbitBundles (dualCover s) xs) y = 0 := by
  obtain ⟨a, ha, rfl⟩ := hy
  have hweak : (orbitBundles (dualCover s) xs).weak a = 0 := by
    apply Finsupp.ext
    intro x
    have hx := hz x
    rw [geometric_coordinate a x] at hx
    have hx' : (orbitBundles (dualCover s) xs).weak a x = 0 := by
      exact_mod_cast hx
    simpa using hx'
  rw [complexRank, LinearMap.baseChange_tmul, hweak, TensorProduct.tmul_zero]

end BMSZ.AC.PacketDescent
