import CombUnipotent.LeviExtension.InducedInverseModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The product of the two normalizing square roots is one. -/
theorem modulus_inverse_product (D : Decomposition Q dk) (q : Q) :
    (Real.sqrt (D.δ q) : ℂ) * (Real.sqrt (D.δ q⁻¹) : ℂ) = 1 := by
  rw [← modulus_product D q q⁻¹]
  simp

end BMSZ.Theory.LeviExtension
