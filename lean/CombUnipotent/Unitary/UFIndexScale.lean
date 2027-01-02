import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import CombUnipotent.Unitary.UFIndexInverse
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Classical Topology InnerProductSpace

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The normalized output still has small seminorm. -/
theorem rayleigh_sequence_scale (b : ℕ → V → ℝ) (x : ℕ → V) (α : ℝ) (hα : 0 < α) (hn : Tendsto (fun n => ‖x n‖) atTop (𝓝 α)) (hs : ∀ n (t : ℝ) (y : V), b n (t • y) = |t| * b n y) (hb : Tendsto (fun n : ℕ => b n (x n)) atTop (𝓝 0)) : Tendsto (fun n : ℕ => b n (rayleighUnit (x n))) atTop (𝓝 0) := by
  simpa [rayleighUnit, hs] using
    ((rayleigh_sequence_inverse x α hα hn).abs).mul hb

end BMSZ.Theory.Paper.JAMS
