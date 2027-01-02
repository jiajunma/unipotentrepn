import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import CombUnipotent.Unitary.UFIndexTolerance
import CombUnipotent.Unitary.UFSelectionModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Classical Topology InnerProductSpace

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For each label the vector residual tends to zero. -/
theorem rayleigh_sequence_error (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (F : Finset J) (a : J → ℝ) (i : ℕ → ℕ) (v : ℕ → V) (hr : ∀ n, (rayleighFamily b T F a) (i n) (v n) (1 / ((n : ℝ) + 1))) (j : J) (hj : j ∈ F) :
    Tendsto (fun n : ℕ => T j (i n) (v n) - a j • v n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact rayleigh_sequence_tolerance (fun n => ‖T j (i n) (v n) - a j • v n‖)
    (fun n => norm_nonneg _) (fun n => (hr n).2 j hj)

end BMSZ.Theory.Paper.JAMS
