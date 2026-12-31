import CombUnipotent.AC.GeometricRanks
import CombUnipotent.AC.OrbitBoundRankCore
import CombUnipotent.AC.OrbitBoundBounded
import CombUnipotent.AC.DetectionTrivialCycle
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.AC.MixedIndexClassicalSimple
import CombUnipotent.Homogeneous.PositiveClasses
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

/-- The target cycle is invariant under isomorphism of pairs with the full compact action. -/
theorem geometric_equivalent (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (M N : Pair s) (hl : M.action.FiniteLength) (hb : M.action.bounded xs) (hn : N.action.FiniteLength) (hnB : N.action.bounded xs) (e : Same M N) :
    pairSymbol hs xs M = pairSymbol hs xs N := by
  obtain ⟨F⟩ := HC.filtration_nonempty hl
  obtain ⟨U⟩ := HC.filtration_nonempty hn
  obtain ⟨f, he⟩ := e
  rw [geometric_symbol hs hx M hl hb F, geometric_symbol hs hx N hn hnB U]
  exact (he.equiv_cycle (E := f) hs hx F U (F.supported_of_bounded hb)).2

end BMSZ.AC.PacketDescent
