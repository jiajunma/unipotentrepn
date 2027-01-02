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

/-- The fixed real isometry carries errors tending to zero to errors tending to zero. -/
theorem rayleigh_sequence_isometry (I : V →ₗᵢ[ℝ] V) (x : ℕ → V) (hx : Tendsto x atTop (𝓝 0)) : Tendsto (fun n : ℕ => I (x n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [I.norm_map] using (tendsto_zero_iff_norm_tendsto_zero.mp hx)

end BMSZ.Theory.Paper.JAMS
