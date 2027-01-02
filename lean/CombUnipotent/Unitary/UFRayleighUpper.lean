import CombUnipotent.Unitary.UFRayleighHom
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An upper estimate after normalization gives one before normalization. -/
theorem rayleigh_upper (D : V →ₗ[ℝ] V) (u : V) (hu : 1 / 2 ≤ ‖u‖) (huu : ‖u‖ ≤ 3 / 2) (ε : ℝ) (he : 0 ≤ ε) (h : ⟪D (rayleighUnit u), rayleighUnit u⟫_ℝ ≤ ε) :
    ⟪D u, u⟫_ℝ ≤ 3 * ε := by
  rw [rayleigh_quadratic D u hu]
  have hsq : ‖u‖ ^ 2 ≤ 3 := by
    nlinarith [(show 0 ≤ (3 / 2 - ‖u‖) * (3 / 2 + ‖u‖) by
      exact mul_nonneg (by linarith) (by linarith))]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg ‖u‖)).trans
    (mul_le_mul_of_nonneg_right hsq he)

end BMSZ.Theory.Paper.JAMS
