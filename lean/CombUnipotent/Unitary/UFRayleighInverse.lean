import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The normalization factor is positive and at most two. -/
theorem rayleigh_inverse (u : V) (hu : 1 / 2 ≤ ‖u‖) : 0 < ‖u‖⁻¹ ∧ ‖u‖⁻¹ ≤ 2 := by
  have hpos : 0 < ‖u‖ := by linarith
  constructor
  · exact inv_pos.mpr hpos
  · rw [← one_div, div_le_iff₀ hpos]
    linarith

end BMSZ.Theory.Paper.JAMS
