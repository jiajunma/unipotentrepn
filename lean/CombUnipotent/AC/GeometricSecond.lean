import CombUnipotent.AC.GeometricRanks
import CombUnipotent.AC.OrbitBoundRankCore
import CombUnipotent.AC.OrbitBoundBounded
import CombUnipotent.AC.DetectionTrivialCycle
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.AC.MixedIndexClassicalSimple
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.GeometricLength
import CombUnipotent.AC.GeometricBounded
import CombUnipotent.AC.GeometricMonotone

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

/-- The second quotient reading is bounded by the first kernel reading. -/
theorem geometric_second (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty)
    (M : Pair s) (U : M.action.Parts) (W : (M.part U).action.Parts)
    (hl : M.action.FiniteLength) (hb : M.action.bounded xs)
    (x : (orbitRanks Q xs).points) :
    geometricRank hs xs ((M.part U).factor W) x ≤
      geometricRank hs xs (M.part U) x := by
  exact geometric_monotone hs hx (M.part U) W
    (geometric_length M U hl).1 (geometric_bounded M U hb).1 x

end BMSZ.AC.PacketDescent
