import CombUnipotent.LeviExtension.InducedCThreeRecover
import CombUnipotent.LeviExtension.InducedInverseModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- A section with zero compact restriction vanishes. -/
theorem invertedCompact_kernel (S : Sections D X Y) (y : Y.V) (h : invertedCompact S y = 0) : y = 0 := by
  apply S.separates
  intro k
  rw [← invertedCompact_recover S y k]
  simp [h]

end BMSZ.Theory.LeviExtension
