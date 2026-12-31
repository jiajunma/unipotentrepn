import CombUnipotent.AC.GeometricRanks
import CombUnipotent.AC.OrbitBoundRankCore
import CombUnipotent.AC.OrbitBoundBounded
import CombUnipotent.AC.DetectionTrivialCycle
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.AC.MixedIndexClassicalSimple
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.GeometricBound
import CombUnipotent.AC.GeometricEquivalent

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

/-- Equivalent members of the ideal sector have equal geometric ranks. -/
theorem geometric_same (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty)
    (hu : (AV.enveloping (matrixLie Q)).variety I ⊆ tracePoint Q '' shapeClosure Q xs)
    (M N : Pair s) (hm : Member I χ M) (hn : Member I χ N) (e : Same M N)
    (x : (orbitRanks Q xs).points) :
    geometricRank hs xs M x = geometricRank hs xs N x := by
  have hl : M.action.FiniteLength := hm.1.length
  have hlN : N.action.FiniteLength := hn.1.length
  have hb : M.action.bounded xs := geometric_bound M hm.2.2.2.1 hu
  have hbN : N.action.bounded xs := geometric_bound N hn.2.2.2.1 hu
  unfold geometricRank
  rw [geometric_equivalent hs hx M N hl hb hlN hbN e]

end BMSZ.AC.PacketDescent
