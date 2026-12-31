import CombUnipotent.AC.GeometricRanks
import CombUnipotent.AC.OrbitBoundRankCore
import CombUnipotent.AC.OrbitBoundBounded
import CombUnipotent.AC.DetectionTrivialCycle
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.AC.MixedIndexClassicalSimple
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.GeometricActual
import CombUnipotent.AC.GeometricRecover
import CombUnipotent.AC.GeometricSymbol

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

/-- A natural pair rank is the exact complex coordinate for every good filtration. -/
theorem geometric_target (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty)
    (M : Pair s) (hl : M.action.FiniteLength) (hb : M.action.bounded xs)
    (F : HC.Filtration M.action) (x : (orbitRanks Q xs).points) :
    (geometricRank hs xs M x : ℂ) =
      orbitRank (dualCover s) x (F.targetCycle hs xs) := by
  rw [geometricRank, geometric_recover _ (geometric_actual hs hx M hl hb) x,
    geometric_symbol hs hx M hl hb F]

end BMSZ.AC.PacketDescent
