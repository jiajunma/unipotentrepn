import CombUnipotent.LeviExtension.InducedInverseModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Evaluate the linear compact restriction. -/
theorem invertedCompact_apply (S : Sections D X Y) (y : Y.V) (k : K) : invertedCompact S y k = invertedSection S y k := by rfl

end BMSZ.Theory.LeviExtension
