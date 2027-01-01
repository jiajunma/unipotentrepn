import CombUnipotent.Unitary.UFFixedNormalize
import CombUnipotent.Unitary.UFFixedModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Metric
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A lower bound for unit vectors controls every nonzero vector. -/
theorem compact_test_scale (p : V → ℝ) (hs : ∀ (a : ℝ) (v : V), 0 < a → p (a • v) = a * p v) (E : Submodule ℝ V) (μ : ℝ) (hl : ∀ x : E, ‖x‖ = 1 → μ ≤ p (x : V)) (x : E) (hx : 0 < ‖x‖) : μ * ‖x‖ ≤ p (x : V) := by
  have hpos : 0 < ‖x‖⁻¹ := inv_pos.mpr hx
  have h := hl (‖x‖⁻¹ • x) (compact_image_unit E x hx)
  change μ ≤ p (‖x‖⁻¹ • (x : V)) at h
  rw [hs (‖x‖⁻¹) (x : V) hpos] at h
  have h' := mul_le_mul_of_nonneg_right h (le_of_lt hx)
  calc
    μ * ‖x‖ ≤ (‖x‖⁻¹ * p (x : V)) * ‖x‖ := h'
    _ = (‖x‖⁻¹ * ‖x‖) * p (x : V) := by ring
    _ = p (x : V) := by rw [inv_mul_cancel₀ (ne_of_gt hx), one_mul]

end BMSZ.Theory.Paper.JAMS
