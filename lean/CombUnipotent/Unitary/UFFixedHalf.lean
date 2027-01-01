import CombUnipotent.Unitary.UFFixedModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Metric
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Approximation within half the norm controls the entire vector. -/
theorem compact_image_half (j : W →ₗᵢ[ℝ] V) (w : W) (v : V) (h : ‖v - j w‖ ≤ ‖w‖ / 2) : ‖w‖ ≤ 2 * ‖v‖ := by
  have hw : ‖w‖ = ‖j w‖ := (j.norm_map w).symm
  have h' : ‖j w‖ ≤ ‖v‖ + ‖v - j w‖ := by
    calc
      ‖j w‖ = ‖v - (v - j w)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖v‖ + ‖v - j w‖ := norm_sub_le _ _
  rw [hw] at h ⊢
  linarith

end BMSZ.Theory.Paper.JAMS
