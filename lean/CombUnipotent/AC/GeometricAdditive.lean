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
import CombUnipotent.AC.GeometricActual
import CombUnipotent.AC.GeometricSplit
import CombUnipotent.AC.GeometricAdd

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

/-- The actual orbit reading is additive on each short exact sequence of subpairs. -/
theorem geometric_additive (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (M : Pair s) (U : M.action.Parts) (hl : M.action.FiniteLength) (hb : M.action.bounded xs) (x : (orbitRanks Q xs).points) :
    geometricRank hs xs (M.factor U) x + geometricRank hs xs (M.part U) x = geometricRank hs xs M x := by
  obtain ⟨hl_part, hl_factor⟩ := geometric_length M U hl
  obtain ⟨hb_part, hb_factor⟩ := geometric_bounded M U hb
  unfold geometricRank
  rw [geometric_split hs hx M U hl hb]
  exact (geometric_add _ _
    (geometric_actual hs hx (M.factor U) hl_factor hb_factor)
    (geometric_actual hs hx (M.part U) hl_part hb_part) x).symm

end BMSZ.AC.PacketDescent
