import CombUnipotent.Unitary.UFFixedMinimum
import CombUnipotent.Unitary.UFFixedPositive
import CombUnipotent.Unitary.UFFixedModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Metric
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- There is a strictly positive uniform lower bound even for an empty sphere. -/
theorem compact_test_sphere_lower (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hz : ∀ v, p v = 0 → v = 0) (hc : Continuous p) (E : Submodule ℝ V) [FiniteDimensional ℝ E] : ∃ μ : ℝ, 0 < μ ∧ ∀ x : E, ‖x‖ = 1 → μ ≤ p (x : V) := by
  classical
  by_cases hs : (Metric.sphere (0 : E) 1).Nonempty
  · obtain ⟨x, hx, hmin⟩ := compact_test_sphere_minimum p hc E hs
    have hxnorm : ‖x‖ = 1 := by
      simpa [Metric.mem_sphere] using hx
    refine ⟨p (x : V), compact_test_positive_unit p hp hz (x : V) hxnorm, ?_⟩
    intro y hy
    apply hmin y
    simpa [Metric.mem_sphere] using hy
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx
    have hxmem : x ∈ Metric.sphere (0 : E) 1 := by
      simpa [Metric.mem_sphere] using hx
    exact (hs ⟨x, hxmem⟩).elim

end BMSZ.Theory.Paper.JAMS
