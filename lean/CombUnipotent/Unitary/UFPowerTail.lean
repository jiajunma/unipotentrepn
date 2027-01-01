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

/-- The power provides a uniform tail bound off the neighbourhood. -/
theorem compact_peak_tail (b : K → ℝ) (h₀ : ∀ k, 0 ≤ b k) (O : Set K) (a : ℝ) (ha : ∀ k, k ∉ O → b k ≤ a) (m : ℕ) : ∀ k, k ∉ O → b k^m ≤ a^m := by
  intro k hk
  exact pow_le_pow_left₀ (h₀ k) (ha k hk) m

end BMSZ.Theory.Paper.JAMS
