import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import CombUnipotent.Unitary.UFPowerCard
import CombUnipotent.Unitary.UFPowerTotal
import CombUnipotent.Unitary.UFPowerScalar
import CombUnipotent.Unitary.UFPowerMax
import CombUnipotent.Unitary.UFPowerTail

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Topology Classical

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The evaluated fixed vector satisfies the required mass and concentration estimates. -/
theorem compact_peak_concentration (x : K → V) (z : V) (hz : z ∈ closure (convexHull ℝ (Set.range x))) (b : K → ℝ) (h₀ : ∀ k, 0 ≤ b k) (hu : ∀ k, b k ≤ 1) (O : Set K) (a r : ℝ) (ha : 0 ≤ a) (har : a < r) (hoff : ∀ k, k ∉ O → b k ≤ a) (s : Finset K) (hcov : ∀ k : K, ∃ h ∈ s, r < b (h⁻¹*k)) (m : ℕ) (he : 8 * (s.card : ℝ) * a^m ≤ r^m) (F : K → V →L[ℝ] ℝ) (c : ℝ) (hf : ∀ h ∈ s, ∀ k, F h (x k) = b (h⁻¹*k) ^ m) (hc : ∀ h ∈ s, F h z = c) : 0 < c ∧ c ≤ 1 ∧ 0 ≤ a^m ∧ 8 * a^m ≤ c ∧ ∀ k, k ∉ O → b k^m ≤ a^m := by
  have hN : 0 < (s.card : ℝ) := compact_peak_card b r s hcov
  have hr : 0 < r := lt_of_le_of_lt ha har
  have htot : r ^ m ≤ (s.card : ℝ) * c :=
    compact_peak_total x z hz b h₀ r hr.le s hcov m F c hf hc
  obtain ⟨hcpos, h8c⟩ := compact_peak_mass (s.card : ℝ) a r c m hN hr he htot
  have hs : s.Nonempty := by
    obtain ⟨h, hh, -⟩ := hcov 1
    exact ⟨h, hh⟩
  have hcle : c ≤ 1 :=
    compact_peak_mass_le_one x z hz b h₀ hu s hs m F c hf hc
  have htail : ∀ k, k ∉ O → b k ^ m ≤ a ^ m :=
    compact_peak_tail b h₀ O a hoff m
  exact ⟨hcpos, hcle, pow_nonneg ha m, h8c, htail⟩

end BMSZ.Theory.Paper.JAMS
