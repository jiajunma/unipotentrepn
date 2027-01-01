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

/-- The limiting mass is positive and dominates eight times the outside bound. -/
theorem compact_peak_mass (N a r c : ℝ) (m : ℕ) (hn : 0 < N) (hr : 0 < r) (he : 8 * N * a^m ≤ r^m) (hl : r^m ≤ N * c) : 0 < c ∧ 8 * a^m ≤ c := by
  have hrm : 0 < r ^ m := pow_pos hr m
  have hNc : 0 < N * c := lt_of_lt_of_le hrm hl
  constructor
  · nlinarith
  · have h : N * (8 * a ^ m) ≤ N * c := by
      calc
        N * (8 * a ^ m) = 8 * N * a ^ m := by ring
        _ ≤ r ^ m := he
        _ ≤ N * c := hl
    nlinarith

end BMSZ.Theory.Paper.JAMS
