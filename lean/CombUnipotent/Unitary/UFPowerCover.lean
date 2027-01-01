import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import CombUnipotent.Unitary.UFPowerOpen

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Topology Classical

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Finitely many translates cover the full compact group. -/
theorem compact_peak_cover [CompactSpace K] (b : K → ℝ) (hb : Continuous b) (h₁ : b 1 = 1) (r : ℝ) (hr : r < 1) : ∃ s : Finset K, ∀ k : K, ∃ h ∈ s, r < b (h⁻¹*k) := by
  classical
  let A : K → Set K := fun h => {k : K | r < b (h⁻¹ * k)}
  have hAopen : ∀ h : K, IsOpen (A h) := fun h => compact_peak_open b hb r h
  have hcover : (Set.univ : Set K) ⊆ ⋃ h : K, A h := by
    intro k _
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    change r < b (k⁻¹ * k)
    rw [inv_mul_cancel, h₁]
    exact hr
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover A hAopen hcover
  refine ⟨s, ?_⟩
  intro k
  have hk : k ∈ ⋃ h ∈ s, A h := hs (Set.mem_univ k)
  obtain ⟨h, hk⟩ := Set.mem_iUnion.mp hk
  obtain ⟨hh, hk⟩ := Set.mem_iUnion.mp hk
  refine ⟨h, hh, ?_⟩
  change r < b (h⁻¹ * k) at hk
  exact hk

end BMSZ.Theory.Paper.JAMS
