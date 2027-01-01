import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import CombUnipotent.Unitary.UFPowerLevel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Topology Classical

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A continuous linear upper bound passes to a closed convex hull. -/
theorem closed_hull_upper (x : K → V) (z : V) (hz : z ∈ closure (convexHull ℝ (Set.range x))) (L : V →L[ℝ] ℝ) (d : ℝ) (hl : ∀ k, L (x k) ≤ d) : L z ≤ d := by
  have h := closed_hull_lower x z hz (-L) (-d) (fun k => by
    simpa using neg_le_neg (hl k))
  simpa using neg_le_neg h

end BMSZ.Theory.Paper.JAMS
