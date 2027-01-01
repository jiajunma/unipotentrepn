import CombUnipotent.LeviExtension.CompactModelBasic
import CombUnipotent.LeviExtension.CompactModelRealization

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The inverse argument puts normalized induction in the left translation convention. -/
def invertedSection (S : Sections D X Y) (y : Y.V) (g : G) : X.V :=
  S.realize y g⁻¹

/-- Restriction in the left convention to the full compact subgroup. -/
def invertedCompact (S : Sections D X Y) : Y.V →ₗ[ℂ] K → X.V :=
  LinearMap.pi (fun k : K =>
    (ContinuousMap.evalCLM ℂ ((k : G)⁻¹)).toLinearMap.comp S.realize.toLinearMap)

end BMSZ.Theory.LeviExtension
