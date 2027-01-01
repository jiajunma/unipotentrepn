import CombUnipotent.Unitary.UFFixedDistance
import CombUnipotent.Unitary.UFFixedModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Metric
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The dominated subadditive test is continuous. -/
theorem compact_test_continuous (p : V → ℝ) (hadd : ∀ u v, p (u+v) ≤ p u + p v) (hd : ∀ v, p v ≤ ‖v‖) : Continuous p := by
  have hL : LipschitzWith 1 p := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simpa using compact_test_dist_le p hadd hd u v
  exact hL.continuous

end BMSZ.Theory.Paper.JAMS
