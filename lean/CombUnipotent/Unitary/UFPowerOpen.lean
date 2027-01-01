import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Normed.Operator.Basic

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Topology Classical

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A left translated superlevel set is open. -/
theorem compact_peak_open (b : K → ℝ) (hb : Continuous b) (r : ℝ) (h : K) : IsOpen {k : K | r < b (h⁻¹*k)} := by
  exact isOpen_lt continuous_const (hb.comp (continuous_const.mul continuous_id))

end BMSZ.Theory.Paper.JAMS
