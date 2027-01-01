import CombUnipotent.LeviExtension.InducedCThreeModulus
import CombUnipotent.LeviExtension.InducedInverseModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The modulus factor for the inverse is the reciprocal. -/
theorem modulus_inverse_value (D : Decomposition Q dk) (q : Q) : (Real.sqrt (D.δ q⁻¹) : ℂ) = (Real.sqrt (D.δ q) : ℂ)⁻¹ := by
  have h := modulus_inverse_product D q
  have ha : (Real.sqrt (D.δ q) : ℂ) ≠ 0 := by
    intro ha
    rw [ha, zero_mul] at h
    exact zero_ne_one h
  apply mul_left_cancel₀ ha
  rw [h, mul_inv_cancel₀ ha]

end BMSZ.Theory.LeviExtension
