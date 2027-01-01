import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The evaluator reads the inverse argument. -/
theorem invertedValue_apply (S : Sections D X Y) (k : K) (y : Y.V) : invertedValue S k y = S.realize y (k : G)⁻¹ := by
  rfl

end BMSZ.Theory.LeviExtension
