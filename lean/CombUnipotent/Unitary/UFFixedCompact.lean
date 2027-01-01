import CombUnipotent.Unitary.UFFixedModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Metric
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The finite-dimensional unit sphere is compact. -/
theorem compact_test_sphere_compact (E : Submodule ℝ V) [FiniteDimensional ℝ E] :
    IsCompact (Metric.sphere (0 : E) 1) := by
  exact isCompact_sphere (0 : E) 1

end BMSZ.Theory.Paper.JAMS
