import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Normalization gives a unit and recovers the vector. -/
theorem rayleigh_unit (u : V) (hu : 1 / 2 ≤ ‖u‖) : ‖rayleighUnit u‖ = 1 ∧ ‖u‖ • rayleighUnit u = u := by
  have hpos : 0 < ‖u‖ := by linarith
  have hne : ‖u‖ ≠ 0 := ne_of_gt hpos
  constructor
  · unfold rayleighUnit
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hne]
  · unfold rayleighUnit
    exact smul_inv_smul₀ hne u

end BMSZ.Theory.Paper.JAMS
