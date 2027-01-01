import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical Topology

variable {K V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Norm homogeneity at a nonnegative scalar. -/
theorem compact_mean_norm_smul (a : ℝ) (v : V) (ha : 0 ≤ a) : ‖a • v‖ = a * ‖v‖ := by
  rw [norm_smul, Real.norm_of_nonneg ha]

end BMSZ.Theory.Paper.JAMS
