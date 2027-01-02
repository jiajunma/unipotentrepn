import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import CombUnipotent.Unitary.UFIndexDistance

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Classical Topology InnerProductSpace

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The first output norm tends to the positive selected value. -/
theorem rayleigh_sequence_norm (x : ℕ → V) (v : ℕ → V) (α : ℝ) (hα : 0 < α) (hv : ∀ n, ‖v n‖ = 1) (hx : Tendsto (fun n : ℕ => x n - α • v n) atTop (𝓝 0)) : Tendsto (fun n => ‖x n‖) atTop (𝓝 α) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    (tendsto_zero_iff_norm_tendsto_zero.mp hx) ?_ ?_
  · exact Filter.Eventually.of_forall fun n => norm_nonneg _
  · exact Filter.Eventually.of_forall fun n =>
      rayleigh_sequence_distance (x n) (v n) α hα (hv n)

end BMSZ.Theory.Paper.JAMS
