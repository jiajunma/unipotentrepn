import CombUnipotent.Unitary.UFRayleighUnit
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The real expectation rescales quadratically. -/
theorem rayleigh_quadratic (D : V →ₗ[ℝ] V) (u : V) (hu : 1 / 2 ≤ ‖u‖) : ⟪D u, u⟫_ℝ = ‖u‖ ^ 2 * ⟪D (rayleighUnit u), rayleighUnit u⟫_ℝ := by
  have h := (rayleigh_unit u hu).2
  calc
    ⟪D u, u⟫_ℝ = ⟪D (‖u‖ • rayleighUnit u), ‖u‖ • rayleighUnit u⟫_ℝ := by
      rw [h]
    _ = ‖u‖ ^ 2 * ⟪D (rayleighUnit u), rayleighUnit u⟫_ℝ := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      ring

end BMSZ.Theory.Paper.JAMS
