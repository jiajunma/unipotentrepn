import CombUnipotent.LeviExtension.InducedInverseModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The inverse argument uses the representative of the inverse element. -/
theorem invertedSection_right (S : Sections D X Y) (y : Y.V) (a : G) (q : Q) :
    invertedSection S y (a * (q : G)) =
      (Real.sqrt (D.δ q⁻¹) : ℂ) • X.act (S.levi q⁻¹) (invertedSection S y a) := by
  simp only [invertedSection]
  rw [mul_inv_rev]
  exact S.covariance q⁻¹ a⁻¹ y

end BMSZ.Theory.LeviExtension
