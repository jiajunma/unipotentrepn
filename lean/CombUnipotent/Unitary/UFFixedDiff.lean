import CombUnipotent.Unitary.UFFixedModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Metric
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Subadditivity and domination give a one-sided difference inequality. -/
theorem compact_test_diff_le (p : V → ℝ) (hadd : ∀ u v, p (u+v) ≤ p u + p v) (hd : ∀ v, p v ≤ ‖v‖) (u v : V) : p u - p v ≤ ‖u-v‖ := by
  have h1 : p u ≤ p (u - v) + p v := by
    simpa using hadd (u - v) v
  have h2 := hd (u - v)
  linarith

end BMSZ.Theory.Paper.JAMS
