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
import CombUnipotent.AC.OrbitBoundBlock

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

/-- The core block is invariant under the full pair action when its generators transform within the ideal. -/
theorem invariant_core
    (u : Duflo (UniversalEnvelopingAlgebra ℂ (matrixLie Q)))
    (hk : ∀ g : G, ∀ a ∈ D.core u χ, ∃ y ∈ D.core u χ,
      ∀ x : X, M.fibre.d a (M.K g x) = M.K g (M.fibre.d y x)) :
    M.Invariant (block M.fibre.d (D.core u χ)) := by exact invariant_block hk

end BMSZ.AC.RankBound
