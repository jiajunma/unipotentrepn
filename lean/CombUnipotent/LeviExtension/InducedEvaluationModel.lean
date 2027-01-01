import CombUnipotent.LeviExtension.CompactModelBasic
import CombUnipotent.LeviExtension.CompactModelRealization

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Linear evaluation at the identity in the given realization. -/
def sectionAtOne (S : Sections D X Y) : Y.V →ₗ[ℂ] X.V :=
  (ContinuousMap.evalCLM ℂ (1 : G)).toLinearMap.comp S.realize.toLinearMap

/-- The part of the inducing space seen by section values. -/
def sectionValues (S : Sections D X Y) : Submodule ℂ X.V :=
  LinearMap.range (sectionAtOne S)

end BMSZ.Theory.LeviExtension
