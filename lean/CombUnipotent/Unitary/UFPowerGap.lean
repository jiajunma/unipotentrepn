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

/-- A uniform strict upper bound away from the identity. -/
theorem compact_peak_gap [CompactSpace K] (b : K → ℝ) (hb : Continuous b) (h₀ : ∀ k, 0 ≤ b k) (h₁ : b 1 = 1) (hp : ∀ k, k ≠ 1 → b k < 1) (O : Set K) (ho : IsOpen O) (hi : 1 ∈ O) : ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ k, k ∉ O → b k ≤ a := by
  by_cases hne : (Oᶜ).Nonempty
  · have hcomp : IsCompact Oᶜ := ho.isClosed_compl.isCompact
    obtain ⟨k₀, hk₀, hmax⟩ := hcomp.exists_isMaxOn hne hb.continuousOn
    have hkO : k₀ ∉ O := hk₀
    have hk1 : k₀ ≠ 1 := by
      intro h
      apply hkO
      rw [h]
      exact hi
    refine ⟨b k₀, h₀ k₀, hp k₀ hk1, ?_⟩
    intro k hk
    exact hmax (show k ∈ Oᶜ from hk)
  · refine ⟨0, le_rfl, zero_lt_one, ?_⟩
    intro k hk
    exact (hne ⟨k, hk⟩).elim

end BMSZ.Theory.Paper.JAMS
