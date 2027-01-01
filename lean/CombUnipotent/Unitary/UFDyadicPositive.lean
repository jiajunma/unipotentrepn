import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A strict witness has positive norm. -/
theorem dyadic_witness_pos (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (m : ℕ) (v : V) (h : (2 : ℝ)^m * p v < ‖v‖) : 0 < ‖v‖ := by
  have hnonneg : 0 ≤ (2 : ℝ) ^ m * p v := mul_nonneg (by positivity) (hp v)
  exact lt_of_le_of_lt hnonneg h

end BMSZ.Theory.Paper.JAMS
