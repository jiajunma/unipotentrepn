import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The quadratic error absorbs at most one cross term. -/
theorem rayleigh_remainder (C t a q : ℝ) (ht : 0 < t) (htC : t * C ≤ 1 / 2) (ha : 0 ≤ a) (hq : -(C * a) ≤ q) : t * a ≤ 2 * t * a + t ^ 2 * q := by
  have h₁ := mul_le_mul_of_nonneg_left hq (sq_nonneg t)
  have htC' : t * C ≤ 1 := by linarith
  have h₂ := mul_le_mul_of_nonneg_right htC' (mul_nonneg (le_of_lt ht) ha)
  linarith only [h₁, h₂]

end BMSZ.Theory.Paper.JAMS
