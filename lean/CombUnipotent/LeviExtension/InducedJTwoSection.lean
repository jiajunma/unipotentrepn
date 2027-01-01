import CombUnipotent.LeviExtension.InducedJTwoRead
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The evaluator is the existing inverted section. -/
theorem invertedValue_section (S : Sections D X Y) (k : K) (y : Y.V) : invertedValue S k y = invertedSection S y (k : G) := by
  rw [invertedValue_apply]
  rfl

end BMSZ.Theory.LeviExtension
