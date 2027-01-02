import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Classical Topology InnerProductSpace

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The normalized first output is eventually a unit vector. -/
theorem rayleigh_sequence_units (x : ℕ → V) (α : ℝ) (hα : 0 < α) (hn : Tendsto (fun n => ‖x n‖) atTop (𝓝 α)) : ∀ᶠ n in atTop, ‖rayleighUnit (x n)‖ = 1 := by
  filter_upwards [(tendsto_order.mp hn).1 0 hα] with n hn
  unfold rayleighUnit
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ (ne_of_gt hn)]

end BMSZ.Theory.Paper.JAMS
