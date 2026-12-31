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

/-- A dense trace projection on the closure is already dense on the stratum. -/
theorem dense_of_closure {n : ℕ} (a : Fin n → matrixLie Q) (ha : AV.DualSpace.Dense (tracePoint Q '' shapeClosure Q xs) a) : AV.DualSpace.Dense (tracePoint Q '' shape Q xs) a := by
  rw [Boundary.test_iff] at ha ⊢
  intro p hp
  refine ha p ?_
  intro x hx
  exact Boundary.vanish_closure (Boundary.substitute (Boundary.regular_test a) p) hp x hx

end BMSZ.AC.RankBound
