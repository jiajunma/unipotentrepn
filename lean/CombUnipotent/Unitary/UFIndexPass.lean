import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import CombUnipotent.Unitary.UFIndexNormalize
import CombUnipotent.Unitary.UFIndexInverse
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Classical Topology InnerProductSpace

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The frequency residual still tends to zero on the normalized output. -/
theorem rayleigh_sequence_pass (D : ℕ → V →ₗ[ℝ] V) (I : V →ₗᵢ[ℝ] V) (x : ℕ → V) (α : ℝ) (β : ℝ) (hα : 0 < α) (hn : Tendsto (fun n => ‖x n‖) atTop (𝓝 α)) (hr : Tendsto (fun n : ℕ => D n (x n) - (β / α) • I (x n)) atTop (𝓝 0)) : Tendsto (fun n : ℕ => D n (rayleighUnit (x n)) - (β / α) • I (rayleighUnit (x n))) atTop (𝓝 0) := by
  simpa only [rayleigh_sequence_normalize, smul_zero] using
    (rayleigh_sequence_inverse x α hα hn).smul hr

end BMSZ.Theory.Paper.JAMS
