import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical Topology

variable {K V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The small tail gives the half-norm bound. -/
theorem compact_mean_mass (c e d : ℝ) (hc : 0 < c) (hsmall : 8*e ≤ c) (hd : 0 ≤ d) :
    c * (d/4) + 2*e*d ≤ c * (d/2) := by
  have h := mul_le_mul_of_nonneg_right hsmall hd
  linarith

end BMSZ.Theory.Paper.JAMS
