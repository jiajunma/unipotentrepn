import CombUnipotent.AC.GeometricRanks
import CombUnipotent.AC.OrbitBoundRankCore
import CombUnipotent.AC.OrbitBoundBounded
import CombUnipotent.AC.DetectionTrivialCycle
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.AC.MixedIndexClassicalSimple
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.MixedIndexClassicalPositive
import CombUnipotent.AC.GeometricZero
import CombUnipotent.AC.GeometricCoreSome
import CombUnipotent.AC.GeometricSame
import CombUnipotent.AC.GeometricFibre
import CombUnipotent.AC.GeometricAdditive
import CombUnipotent.AC.GeometricBound
import CombUnipotent.AC.GeometricSecond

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

/-- Positivity on the geometric partition gives positivity for every member. -/
theorem geometric_classical_positive (u : Duflo (UniversalEnvelopingAlgebra ℂ (matrixLie Q))) (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (hk : D.core u ψ ≤ I)
    (hd : AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤ AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).variety (D.core u ψ)))
    (hu : (AV.enveloping (matrixLie Q)).variety I ⊆ tracePoint Q '' shapeClosure Q xs)
    [Finite L] (F : L → Pair s)
    (π : (orbitRanks Q xs).points → L)
    (ho : Function.Surjective π)
    (hl : ∀ i, (F i).action.FiniteLength)
    (hi : ∀ i, I ≤ (F i).action.fibre.ann)
    (hc : ∀ i, Sector χ (F i))
    (T : ∀ i, HC.Filtration (F i).action)
    (hr : ∀ i x, orbitRank (dualCover s) x ((T i).targetCycle hs xs) = if π x = i then 1 else 0)
    (h : ListBound I χ s (Nat.card L))
    (𝔤₀ : Set Q.g) (hB : ∀ i, ∃ B : Analysis.Positive.Form (F i).E, PositiveOn 𝔤₀ (F i) B)
    (M : Pair s) (hM : Member I χ M) :
    ∃ B : Analysis.Positive.Form M.E, PositiveOn 𝔤₀ M B := by
  refine mixed_classical_positive hs F (geometricRank hs xs) π ho ?_ hl hi hc ?_ ?_ ?_ ?_ ?_ h 𝔤₀ hB M hM
  · intro i hE x
    exact geometric_zero hs xs (F i) hE x
  · intro M' hM'
    exact geometric_core_some u hs hx hk hd hu M' hM'
  · intro M' N' hm hn e x
    exact geometric_same hs hx hu M' N' hm hn e x
  · exact geometric_fibre hs hx hu F π hl hi T hr
  · intro i U _hU x
    exact geometric_additive hs hx (F i) U (hl i) (geometric_bound (F i) (hi i) hu) x
  · intro i U _hU W _hW x
    exact geometric_second hs hx (F i) U W (hl i) (geometric_bound (F i) (hi i) hu) x

end BMSZ.AC.PacketDescent
