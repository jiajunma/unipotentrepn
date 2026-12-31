import CombUnipotent.Annihilator.ActualProjection
import CombUnipotent.Annihilator.Series
import CombUnipotent.AC.DualUnions
import CombUnipotent.Theory.MixedBoundGrowthCriterion
import CombUnipotent.Theory.DufloMatrix
import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.HCIrreducible
import CombUnipotent.AC.DetectionIdeal
import CombUnipotent.AC.DetectionMeet
import CombUnipotent.Theory.MixedBoundClosed
import CombUnipotent.AC.BoundaryRelation
import CombUnipotent.AC.OrbitProjection
import CombUnipotent.AC.DetectionIdentify
import CombUnipotent.AC.OrbitBoundDimension
import CombUnipotent.AC.OrbitBoundNonzero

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

/-- A nonzero bounded pair over the prescribed invariant equations has the exact stratum dimension. -/
theorem ann_dimension [Nontrivial X]
    (u : Duflo (UniversalEnvelopingAlgebra ℂ (matrixLie Q)))
    (he : D.Equations χ M.fibre.ann)
    (hl : AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤
      AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).variety (D.core u χ)))
    (hb : M.bounded xs) :
    AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).av M.fibre) =
      AV.DualSpace.dim (tracePoint Q '' shape Q xs) := by
  exact le_antisymm (bounded_upper hb) (ann_lower u he hl)

end BMSZ.AC.RankBound
