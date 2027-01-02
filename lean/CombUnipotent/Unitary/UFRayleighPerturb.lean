import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The correction has norm at most one half. -/
theorem rayleigh_perturb (D : V →ₗ[ℝ] V) (C : ℝ) (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖) (t : ℝ) (ht : 0 < t) (htC : t * C ≤ 1 / 2) (v : V) (hv : ‖v‖ = 1) : ‖t • D v‖ ≤ 1 / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  calc
    t * ‖D v‖ ≤ t * (C * ‖v‖) := mul_le_mul_of_nonneg_left (hD v) (le_of_lt ht)
    _ = t * C := by rw [hv, mul_one]
    _ ≤ 1 / 2 := htC

end BMSZ.Theory.Paper.JAMS
