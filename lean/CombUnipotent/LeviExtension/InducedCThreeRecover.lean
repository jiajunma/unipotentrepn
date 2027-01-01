import CombUnipotent.LeviExtension.InducedCThreeApply
import CombUnipotent.LeviExtension.InducedCThreeInvert
import CombUnipotent.LeviExtension.InducedInverseModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Read the original compact values. -/
theorem invertedCompact_recover (S : Sections D X Y) (y : Y.V) (k : K) :
    invertedCompact S y k⁻¹ = S.realize y k := by
  rw [invertedCompact_apply]
  simpa only [Subgroup.coe_inv] using invertedSection_inv S y (k : G)

end BMSZ.Theory.LeviExtension
