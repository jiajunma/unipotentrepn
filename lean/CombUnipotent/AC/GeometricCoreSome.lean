import CombUnipotent.AC.GeometricRanks
import CombUnipotent.AC.OrbitBoundRankCore
import CombUnipotent.AC.OrbitBoundBounded
import CombUnipotent.AC.DetectionTrivialCycle
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.AC.MixedIndexClassicalSimple
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.GeometricBound
import CombUnipotent.AC.GeometricSymbol
import CombUnipotent.AC.GeometricSome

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

/-- The lower stable-core estimate and the ideal upper bound detect every simple member. -/
theorem geometric_core_some (u : Duflo (UniversalEnvelopingAlgebra ℂ (matrixLie Q))) (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (hk : D.core u ψ ≤ I)
    (hd : AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤ AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).variety (D.core u ψ)))
    (hu : (AV.enveloping (matrixLie Q)).variety I ⊆ tracePoint Q '' shapeClosure Q xs)
    (M : Pair s) (hM : Member I χ M) :
    ∃ x, 0 < geometricRank hs xs M x := by
  obtain ⟨T⟩ := HC.filtration_nonempty hM.1.length
  have hb : M.action.bounded xs := geometric_bound M hM.2.2.2.1 hu
  have he : D.Equations ψ M.action.fibre.ann :=
    RankBound.equations_of_core u (hk.trans hM.2.2.2.1)
  have hr : complexRank (orbitBundles (dualCover s) xs) (T.targetCycle hs xs) ≠ 0 :=
    (RankBound.rank_iff_nontrivial u hs hx T he hd hb).mpr hM.1.1
  obtain ⟨x, hpos⟩ := geometric_some (T.targetCycle hs xs)
    (T.actual_target hs (T.supported_of_bounded hb)) hr
  refine ⟨x, ?_⟩
  unfold geometricRank
  rw [geometric_symbol hs hx M hM.1.length hb T]
  exact hpos

end BMSZ.AC.PacketDescent
