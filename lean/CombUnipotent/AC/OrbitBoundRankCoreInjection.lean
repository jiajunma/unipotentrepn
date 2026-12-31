import CombUnipotent.AC.OrbitBoundMeets
import CombUnipotent.AC.OrbitBoundN5Core
import CombUnipotent.AC.DetectionTrivialCycle
import CombUnipotent.AC.DetectionRecover
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.TopDetectionCycle
import CombUnipotent.AC.OrbitBoundRankInjection
import CombUnipotent.AC.OrbitBoundCoreEquation
import CombUnipotent.AC.OrbitBoundCoreBound

noncomputable section
namespace BMSZ.AC.RankBound
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}
  [FiniteDimensional ℂ V] {xs : DualPart}
open BMSZ.Theory BMSZ.Theory.Annihilator BMSZ.Theory.TypeAPacket Counting.Continuation
attribute [local instance 2000] LieRing.ofAssociativeRing
variable {ι : Type}
  {D : Central.Extension (UniversalEnvelopingAlgebra ℂ (matrixLie Q)) ι}
  {χ : Character (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {J : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}

/-- The stable-core test for loss of ranks is exact. -/
theorem rank_injective_of_core
    (u : Duflo (UniversalEnvelopingAlgebra ℂ (matrixLie Q)))
    (p : HC.Projection M N) (hs : ClassicalCover s)
    (hx : (shape Q xs).Nonempty) (F : HC.Filtration M) (U : HC.Filtration N)
    (hk : (D.core u χ) ≤ M.fibre.ann)
    (hl : AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤ AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).variety (D.core u χ)))
    (hu : (AV.enveloping (matrixLie Q)).variety (D.core u χ) ⊆ tracePoint Q '' shapeClosure Q xs) :
    complexRank (orbitBundles (dualCover s) xs) (U.targetCycle hs xs) = complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs) ↔ Function.Injective p.p := by
  exact rank_iff_injective u p hs hx F U (equations_of_core u hk) hl (bounded_of_core u hk hu)

end BMSZ.AC.RankBound
