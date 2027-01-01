import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Normalization by the reciprocal norm gives a unit vector. -/
theorem dyadic_unit_norm (v : V) (h : 0 < ‖v‖) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ (ne_of_gt h)]

end BMSZ.Theory.Paper.JAMS
