import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Cauchy Schwarz gives the lower quadratic form estimate. -/
theorem rayleigh_lower (D : V →ₗ[ℝ] V) (C : ℝ) (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖) (v : V) : -(C * ‖v‖ ^ 2) ≤ ⟪D v, v⟫_ℝ := by
  apply neg_le_of_abs_le
  calc
    |⟪D v, v⟫_ℝ| ≤ ‖D v‖ * ‖v‖ := abs_real_inner_le_norm (D v) v
    _ ≤ (C * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (hD v) (norm_nonneg v)
    _ = C * ‖v‖ ^ 2 := by ring

end BMSZ.Theory.Paper.JAMS
