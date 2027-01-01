import CombUnipotent.LeviExtension.InducedCThreeApply
import CombUnipotent.LeviExtension.InducedCThreeTranslate
import CombUnipotent.LeviExtension.InducedInverseModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Compact restriction intertwines the full compact action. -/
theorem invertedCompact_translate (S : Sections D X Y) (y : Y.V) (k l : K) :
    invertedCompact S (Y.act (k : G) y) l = invertedCompact S y (k⁻¹ * l) := by
  rw [invertedCompact_apply S (Y.act (k : G) y) l,
    invertedCompact_apply S y (k⁻¹ * l),
    invertedSection_translate S y (k : G) l]
  congr 1

end BMSZ.Theory.LeviExtension
