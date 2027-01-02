import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A common positive step can be taken for any nonnegative bound. -/
theorem rayleigh_time (C : ℝ) (hC : 0 ≤ C) : ∃ t : ℝ, 0 < t ∧ t * C ≤ 1 / 2 := by
  refine ⟨1 / (2 * (C + 1)), ?_, ?_⟩
  · exact div_pos (by norm_num) (by linarith)
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (C + 1))]
    linarith

end BMSZ.Theory.Paper.JAMS
