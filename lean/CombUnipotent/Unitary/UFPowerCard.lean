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

/-- Every such cover has positive cardinal. -/
theorem compact_peak_card (b : K → ℝ) (r : ℝ) (s : Finset K) (hcov : ∀ k : K, ∃ h ∈ s, r < b (h⁻¹*k)) : 0 < (s.card : ℝ) := by
  obtain ⟨h, hs, _⟩ := hcov 1
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨h, hs⟩
  exact_mod_cast hpos

end BMSZ.Theory.Paper.JAMS
