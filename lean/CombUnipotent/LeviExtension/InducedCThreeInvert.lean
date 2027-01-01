import CombUnipotent.LeviExtension.InducedInverseModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Double inversion recovers the given section. -/
theorem invertedSection_inv (S : Sections D X Y) (y : Y.V) (a : G) : invertedSection S y a⁻¹ = S.realize y a := by
  simp only [invertedSection, inv_inv]

end BMSZ.Theory.LeviExtension
