import CombUnipotent.Unitary.UFFixedDiff
import CombUnipotent.Unitary.UFFixedModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Metric
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A dominated subadditive test is nonexpanding. -/
theorem compact_test_dist_le (p : V → ℝ) (hadd : ∀ u v, p (u+v) ≤ p u + p v) (hd : ∀ v, p v ≤ ‖v‖) (u v : V) :
    dist (p u) (p v) ≤ dist u v := by
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  constructor
  · have h := compact_test_diff_le p hadd hd v u
    rw [norm_sub_rev] at h
    linarith
  · exact compact_test_diff_le p hadd hd u v

end BMSZ.Theory.Paper.JAMS
