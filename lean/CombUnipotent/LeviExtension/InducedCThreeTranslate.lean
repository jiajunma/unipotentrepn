import CombUnipotent.LeviExtension.InducedInverseModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The entire target acts by left translation. -/
theorem invertedSection_translate (S : Sections D X Y) (y : Y.V) (g a : G) : invertedSection S (Y.act g y) a = invertedSection S y (g⁻¹ * a) := by
  unfold invertedSection
  simpa [mul_inv_rev] using S.translate g a⁻¹ y

end BMSZ.Theory.LeviExtension
