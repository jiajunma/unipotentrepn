import CombUnipotent.Unitary.UFMeanNormScale
import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical Topology

variable {K V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A small translation gives the weighted near bound. -/
theorem compact_mean_near (w v : V) (a e : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e) (hv : ‖v-w‖ ≤ ‖w‖/4) : ‖a • v - a • w‖ ≤ a * (‖w‖/4) + 2*e*‖w‖ := by
  rw [← smul_sub, compact_mean_norm_smul a (v - w) ha]
  have hmul : a * ‖v - w‖ ≤ a * (‖w‖ / 4) := mul_le_mul_of_nonneg_left hv ha
  have hnn : 0 ≤ 2 * e * ‖w‖ :=
    mul_nonneg (mul_nonneg (by norm_num) he) (norm_nonneg w)
  linarith

end BMSZ.Theory.Paper.JAMS
