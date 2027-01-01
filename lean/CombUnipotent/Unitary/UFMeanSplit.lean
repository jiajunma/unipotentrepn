import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical Topology

variable {K V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The residual of the pair is linear. -/
theorem compact_residual_split (x y : ℝ × V) (u : V) (a b : ℝ) :
    (a • x + b • y).2 - (a • x + b • y).1 • u =
      a • (x.2 - x.1 • u) + b • (y.2 - y.1 • u) := by
  change a • x.2 + b • y.2 - (a • x.1 + b • y.1) • u =
    a • (x.2 - x.1 • u) + b • (y.2 - y.1 • u)
  simp only [smul_eq_mul, add_smul, mul_smul, smul_sub]
  rw [add_sub_add_comm]

end BMSZ.Theory.Paper.JAMS
