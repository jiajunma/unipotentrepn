import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Classical Topology InnerProductSpace

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Reciprocal norms tend to the reciprocal first value. -/
theorem rayleigh_sequence_inverse (x : ℕ → V) (α : ℝ) (hα : 0 < α) (hn : Tendsto (fun n => ‖x n‖) atTop (𝓝 α)) : Tendsto (fun n => ‖x n‖⁻¹) atTop (𝓝 α⁻¹) := by
  exact hn.inv₀ hα.ne'

end BMSZ.Theory.Paper.JAMS
