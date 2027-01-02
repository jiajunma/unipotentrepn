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

/-- A nonnegative sequence below the reciprocal tolerances tends to zero. -/
theorem rayleigh_sequence_tolerance (f : ℕ → ℝ) (hp : ∀ n, 0 ≤ f n) (hf : ∀ n, f n ≤ 1 / ((n : ℝ) + 1)) : Tendsto f atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat hp hf

end BMSZ.Theory.Paper.JAMS
