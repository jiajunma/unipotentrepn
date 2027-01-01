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

/-- One large term bounds the sum of the translated powers. -/
theorem compact_peak_sum (b : K → ℝ) (h₀ : ∀ k, 0 ≤ b k) (r : ℝ) (hr : 0 ≤ r) (s : Finset K) (hcov : ∀ k : K, ∃ h ∈ s, r < b (h⁻¹*k)) (m : ℕ) (k : K) : r^m ≤ ∑ h ∈ s, b (h⁻¹*k)^m := by
  obtain ⟨h, hs, hh⟩ := hcov k
  calc
    r ^ m ≤ b (h⁻¹ * k) ^ m := pow_le_pow_left₀ hr hh.le m
    _ ≤ ∑ i ∈ s, b (i⁻¹ * k) ^ m :=
      Finset.single_le_sum (fun i _ => pow_nonneg (h₀ (i⁻¹ * k)) m) hs

end BMSZ.Theory.Paper.JAMS
