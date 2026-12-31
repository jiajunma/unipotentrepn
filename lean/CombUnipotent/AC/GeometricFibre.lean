import CombUnipotent.AC.GeometricRanks
import CombUnipotent.AC.OrbitBoundRankCore
import CombUnipotent.AC.OrbitBoundBounded
import CombUnipotent.AC.DetectionTrivialCycle
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.AC.MixedIndexClassicalSimple
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.GeometricBound
import CombUnipotent.AC.GeometricIndicator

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

/-- A partition of actual top cycles with coefficient one gives the natural fibre formula. -/
theorem geometric_fibre (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty)
    (hu : (AV.enveloping (matrixLie Q)).variety I ⊆ tracePoint Q '' shapeClosure Q xs)
    [Finite L] (F : L → Pair s)
    (π : (orbitRanks Q xs).points → L)
    (hl : ∀ i, (F i).action.FiniteLength)
    (hi : ∀ i, I ≤ (F i).action.fibre.ann)
    (T : ∀ i, HC.Filtration (F i).action)
    (hr : ∀ i x, orbitRank (dualCover s) x ((T i).targetCycle hs xs) = if π x = i then 1 else 0) :
    ∀ i x, geometricRank hs xs (F i) x = if π x = i then 1 else 0 := by
  intro i x
  have hb := geometric_bound (F i) (hi i) hu
  refine geometric_indicator hs hx (F i) (hl i) hb (T i) x
    (if π x = i then 1 else 0) ?_
  rw [hr i x]
  split <;> simp

end BMSZ.AC.PacketDescent
