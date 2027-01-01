import CombUnipotent.Unitary.UFMeanNormScale
import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical Topology

variable {K V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A small weight controls the residual of any bounded translate. -/
theorem compact_mean_far (w v : V) (a e : ℝ) (ha : 0 ≤ a) (he : a ≤ e) (hv : ‖v‖ ≤ ‖w‖) :
    ‖a • v - a • w‖ ≤ a * (‖w‖/4) + 2*e*‖w‖ := by
  have hdiff : ‖v - w‖ ≤ 2 * ‖w‖ := by
    have h := norm_sub_le v w
    linarith
  rw [← smul_sub, compact_mean_norm_smul a (v - w) ha]
  have h1 : a * ‖v - w‖ ≤ a * (2 * ‖w‖) :=
    mul_le_mul_of_nonneg_left hdiff ha
  have h2 : a * (2 * ‖w‖) ≤ e * (2 * ‖w‖) :=
    mul_le_mul_of_nonneg_right he (mul_nonneg (by norm_num) (norm_nonneg w))
  have h3 : 0 ≤ a * (‖w‖ / 4) :=
    mul_nonneg ha (div_nonneg (norm_nonneg w) (by norm_num))
  calc
    a * ‖v - w‖ ≤ a * (2 * ‖w‖) := h1
    _ ≤ e * (2 * ‖w‖) := h2
    _ = 2 * e * ‖w‖ := by ring
    _ ≤ a * (‖w‖ / 4) + 2 * e * ‖w‖ := by linarith

end BMSZ.Theory.Paper.JAMS
