import CombUnipotent.Theory.JAMSWeakDerivative
import CombUnipotent.Analysis.OpenCellClosureTensorDeriv

/-! # Continuous operators determined by scalar orbit derivatives -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Theory.InducedUnitary
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open scoped ContDiff

/-- The derivative on all vectors of the original space along a fixed path.
The assumptions on the path will be specified at each application. -/
def PathOperator {G : Type} [Group G] (X : Action G) (c : ℝ → G)
    (D : X.V →L[ℂ] X.V) : Prop :=
  ∀ (v : X.V) (L : X.V →L[ℂ] ℂ),
    HasDerivAt (fun t ↦ L (X.act (c t) v)) (L (D v)) 0

end BMSZ.Theory.Paper.JAMS.Family
