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

/-- Subtract the true kernel symbol under the canonical quotient. -/
theorem geometric_exact (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (M : Pair s)
    (U : M.action.Parts) (hl : M.action.FiniteLength) (hb : M.action.bounded xs) :
    pairSymbol hs xs M =
      pairSymbol hs xs (M.factor U) + pairSymbol hs xs (M.part (M.dropKernel U)) := by
  classical
  obtain ⟨F⟩ := HC.filtration_nonempty hl
  let p := M.drop U
  obtain ⟨hker, hquot⟩ := p.length hl
  obtain ⟨bker, bquot⟩ := p.seq.bounded_iff.mp hb
  rw [geometric_symbol hs hx M hl hb F,
    geometric_symbol hs hx (M.factor U) hquot bquot (p.image F),
    geometric_symbol hs hx (M.part (M.dropKernel U)) hker bker (p.kernel F)]
  exact (p.formula hs hx F (F.supported_of_bounded hb) (p.image F) (p.kernel F)).2.2

end BMSZ.AC.PacketDescent
