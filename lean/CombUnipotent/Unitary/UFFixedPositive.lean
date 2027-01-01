import CombUnipotent.Unitary.UFFixedModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Metric
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A separating test is positive on the unit sphere. -/
theorem compact_test_positive_unit (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hz : ∀ v, p v = 0 → v = 0) (v : V) (hv : ‖v‖ = 1) : 0 < p v := by
  have hne : p v ≠ 0 := by
    intro h
    have hv0 : v = 0 := hz v h
    rw [hv0] at hv
    simp at hv
  exact lt_of_le_of_ne (hp v) hne.symm

end BMSZ.Theory.Paper.JAMS
