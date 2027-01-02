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

/-- The norm of the first output differs little from the positive value. -/
theorem rayleigh_sequence_distance (x v : V) (α : ℝ) (hα : 0 < α) (hv : ‖v‖ = 1) : ‖‖x‖ - α‖ ≤ ‖x - α • v‖ := by
  have h := abs_norm_sub_norm_le x (α • v)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα, hv, mul_one] at h
  rwa [Real.norm_eq_abs]

end BMSZ.Theory.Paper.JAMS
