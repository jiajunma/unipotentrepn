import CombUnipotent.LeviExtension.InducedCThreeRecover
import CombUnipotent.LeviExtension.InducedInverseModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Compact values reconstruct the full normalized section. -/
theorem invertedCompact_extension (S : Sections D X Y) (y : Y.V) (a : G) : S.realize y a = (Real.sqrt (D.δ (D.q a)) : ℂ) • X.act (S.levi (D.q a)) (invertedCompact S y (D.κ a)⁻¹) := by
  rw [invertedCompact_recover S y (D.κ a)]
  exact S.decompose a y

end BMSZ.Theory.LeviExtension
