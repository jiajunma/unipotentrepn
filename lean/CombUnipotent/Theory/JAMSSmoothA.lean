import CombUnipotent.Theory.JAMSPathExistence
import CombUnipotent.Theory.JAMSMatrixRealAction
import CombUnipotent.Theory.JAMSTypeAColumnLaws
import CombUnipotent.Theory.JAMSUniqueRealDifferential

/-! # Smoothness before an enveloping action in the four type A rows -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact
open scoped Matrix.Norms.Operator
open BMSZ.Theory
open BMSZ.Theory.InducedUnitary BMSZ.Theory.GoodOscillator
open scoped ContDiff

/-- The smoothness and topological tests on the original type A space.
These make no reference to an infinitesimal action. -/
def SmoothA {G : Type} [Group G] [TopologicalSpace G] (X : Action G) : Prop :=
  PolynormableSpace ℂ X.V ∧ FirstCountableTopology X.V ∧
    @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _) ∧
    (∀ v, Continuous fun g ↦ X.act g v) ∧
    ∀ c : ℝ → G, Direction c → ∀ v (L : X.V →L[ℂ] ℂ),
      ContDiff ℝ ∞ (fun t ↦ L (X.act (c t) v))

end BMSZ.Theory.Paper.JAMS.Family
