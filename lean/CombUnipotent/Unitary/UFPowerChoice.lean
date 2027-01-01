import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import CombUnipotent.Unitary.UFPowerGap
import CombUnipotent.Unitary.UFPowerCover
import CombUnipotent.Unitary.UFPowerCard
import CombUnipotent.Unitary.UFPowerDecay

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Topology Classical

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- One power and one finite cover for the full complement. -/
theorem compact_peak_choice [CompactSpace K] (b : K → ℝ) (hb : Continuous b) (h₀ : ∀ k, 0 ≤ b k) (h₁ : b 1 = 1) (hp : ∀ k, k ≠ 1 → b k < 1) (O : Set K) (ho : IsOpen O) (hi : 1 ∈ O) : ∃ a r : ℝ, ∃ s : Finset K, ∃ m : ℕ, 0 ≤ a ∧ a < r ∧ r < 1 ∧ 0 < m ∧ (∀ k, k ∉ O → b k ≤ a) ∧ (∀ k : K, ∃ h ∈ s, r < b (h⁻¹*k)) ∧ 8 * (s.card : ℝ) * a^m ≤ r^m := by
  obtain ⟨a, ha, ha', hbound⟩ := compact_peak_gap b hb h₀ h₁ hp O ho hi
  obtain ⟨r, har, hr⟩ := exists_between ha'
  obtain ⟨s, hcov⟩ := compact_peak_cover b hb h₁ r hr
  have hN : 0 < (s.card : ℝ) := compact_peak_card b r s hcov
  obtain ⟨m, hm, hpow⟩ := compact_peak_exponent a r (s.card : ℝ) ha har hN
  exact ⟨a, r, s, m, ha, har, hr, hm, hbound, hcov, hpow⟩

end BMSZ.Theory.Paper.JAMS
