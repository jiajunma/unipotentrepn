import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Metric
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A single finite-dimensional image and an approximation on the whole radius cone. -/
def compactApproxAt (j : W →ₗᵢ[ℝ] V) (p : V → ℝ) (L : W → ℝ) (R : ℝ) : Prop :=
  ∃ E : Submodule ℝ V, FiniteDimensional ℝ E ∧ ∃ B : W → V, ∀ w : W,
    L w ≤ R * ‖w‖ → B w ∈ E ∧ ‖B w - j w‖ ≤ ‖w‖ / 2 ∧ p (B w) ≤ p (j w)

end BMSZ.Theory.Paper.JAMS
