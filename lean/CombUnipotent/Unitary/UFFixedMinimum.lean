import CombUnipotent.Unitary.UFFixedCompact
import CombUnipotent.Unitary.UFFixedModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Metric
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- On a nonempty sphere the minimum is attained. -/
theorem compact_test_sphere_minimum (p : V → ℝ) (hc : Continuous p) (E : Submodule ℝ V) [FiniteDimensional ℝ E] (he : (Metric.sphere (0 : E) 1).Nonempty) : ∃ x ∈ Metric.sphere (0 : E) 1, ∀ y ∈ Metric.sphere (0 : E) 1, p (x : V) ≤ p (y : V) := by
  have hcont : Continuous (fun x : E => p (x : V)) :=
    hc.comp continuous_subtype_val
  obtain ⟨x, hx, hxmin⟩ :=
    (compact_test_sphere_compact E).exists_isMinOn he hcont.continuousOn
  exact ⟨x, hx, fun y hy => hxmin hy⟩

end BMSZ.Theory.Paper.JAMS
