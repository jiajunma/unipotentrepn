import CombUnipotent.Unitary.UFFixedBound
import CombUnipotent.Unitary.UFFixedHalf
import CombUnipotent.Unitary.UFFixedModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Metric
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- One common finite-dimensional image gives one bound for the entire radius cone. -/
theorem compact_image_radius_bound (j : W →ₗᵢ[ℝ] V) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hz : ∀ v, p v = 0 → v = 0) (hc : Continuous p) (hs : ∀ (a : ℝ) (v : V), 0 < a → p (a • v) = a * p v) (L : W → ℝ) (R : ℝ) (h : compactApproxAt j p L R) : ∃ A : ℝ, 0 < A ∧ ∀ w : W, L w ≤ R * ‖w‖ → ‖w‖ ≤ A * p (j w) := by
  rcases h with ⟨E, hE, B, hB⟩
  letI : FiniteDimensional ℝ E := hE
  obtain ⟨C, hC, hCb⟩ := compact_test_finite_bound p hp hz hc hs E
  refine ⟨2 * C, mul_pos (by norm_num) hC, ?_⟩
  intro w hw
  rcases hB w hw with ⟨hBwE, hBwdist, hpBw⟩
  have hw' : ‖w‖ ≤ 2 * ‖B w‖ := compact_image_half j w (B w) hBwdist
  have hBnorm : ‖B w‖ ≤ C * p (B w) := hCb (B w) hBwE
  calc
    ‖w‖ ≤ 2 * ‖B w‖ := hw'
    _ ≤ 2 * (C * p (B w)) := mul_le_mul_of_nonneg_left hBnorm (by norm_num)
    _ ≤ 2 * (C * p (j w)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpBw hC.le) (by norm_num)
    _ = (2 * C) * p (j w) := by ring

end BMSZ.Theory.Paper.JAMS
