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
import CombUnipotent.AC.OrbitBoundCoreEquation
import CombUnipotent.AC.OrbitBoundCoreBound
import CombUnipotent.AC.OrbitBoundN5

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

/-- A pair killed by the core agrees with a simple quotient at equal ranks. -/
theorem simple_of_core
    (u : Duflo (UniversalEnvelopingAlgebra ℂ (matrixLie Q))) (p : HC.Projection M N)
    (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (F : HC.Filtration M) (U : HC.Filtration N)
    (hk : (D.core u χ) ≤ M.fibre.ann)
    (hl : AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤ AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).variety (D.core u χ)))
    (hu : (AV.enveloping (matrixLie Q)).variety (D.core u χ) ⊆ tracePoint Q '' shapeClosure Q xs)
    (eq : complexRank (orbitBundles (dualCover s) xs) (U.targetCycle hs xs) = complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs))
    (hn : N.Irreducible) :
    M.Irreducible ∧ ∃ e : X ≃ₗ[ℂ] Y, e.toLinearMap = p.p ∧
      HC.Respects M N e.toLinearMap ∧ HC.Respects N M e.symm.toLinearMap := by
  exact simple_of_character u p hs hx F U (equations_of_core u hk) hl (bounded_of_core u hk hu) eq hn

end BMSZ.AC.RankBound
