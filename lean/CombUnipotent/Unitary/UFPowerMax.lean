import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import CombUnipotent.Unitary.UFPowerCeiling

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Topology Classical

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The mass is at most one under unit bounds. -/
theorem compact_peak_mass_le_one (x : K → V) (z : V) (hz : z ∈ closure (convexHull ℝ (Set.range x))) (b : K → ℝ) (h₀ : ∀ k, 0 ≤ b k) (hu : ∀ k, b k ≤ 1) (s : Finset K) (hs : s.Nonempty) (m : ℕ) (F : K → V →L[ℝ] ℝ) (c : ℝ) (hf : ∀ h ∈ s, ∀ k, F h (x k) = b (h⁻¹*k) ^ m) (hc : ∀ h ∈ s, F h z = c) : c ≤ 1 := by
  obtain ⟨h, hh⟩ := hs
  have hle : F h z ≤ 1 := closed_hull_upper x z hz (F h) 1 (by
    intro k
    rw [hf h hh k]
    exact pow_le_one₀ (h₀ _) (hu _))
  rw [hc h hh] at hle
  exact hle

end BMSZ.Theory.Paper.JAMS
