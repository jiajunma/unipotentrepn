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
import CombUnipotent.AC.OrbitBoundPairPower
import CombUnipotent.AC.OrbitBoundCoreStable
import CombUnipotent.AC.OrbitBoundDescent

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

/-- A simple bounded pair is killed by the full stable core. -/
theorem kills_core
    (u : Duflo (UniversalEnvelopingAlgebra ℂ (matrixLie Q))) (hi : M.Irreducible)
    (he : D.Equations χ M.fibre.ann) (hl : AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤ AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).variety (D.core u χ)))
    (hb : M.bounded xs)
    (hk : ∀ g : G, ∀ a ∈ (D.core u χ), ∃ y ∈ (D.core u χ), ∀ x : X, M.fibre.d a (M.K g x) = M.K g (M.fibre.d y x)) :
    D.core u χ ≤ M.fibre.ann := by
  haveI : Nontrivial X := hi.1
  obtain ⟨m, hm, hp⟩ := power_of_bounded u he hl hb
  exact kills_of_power hi (invariant_core u hk) hp

end BMSZ.AC.RankBound
