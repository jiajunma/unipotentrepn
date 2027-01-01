import CombUnipotent.Unitary.UFFixedModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Metric
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Positive-norm vectors normalize inside their subspace. -/
theorem compact_image_unit (E : Submodule ℝ V) (x : E) (hx : 0 < ‖x‖) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx),
    inv_mul_cancel₀ (ne_of_gt hx)]

end BMSZ.Theory.Paper.JAMS
