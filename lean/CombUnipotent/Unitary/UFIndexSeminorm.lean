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

/-- The seminorm values converge to zero. -/
theorem rayleigh_sequence_seminorm (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (F : Finset J) (a : J → ℝ) (i : ℕ → ℕ) (v : ℕ → V) (hp : ∀ i x, 0 ≤ b i x) (hr : ∀ n, (rayleighFamily b T F a) (i n) (v n) (1 / ((n : ℝ) + 1))) : Tendsto (fun n : ℕ => b (i n) (v n)) atTop (𝓝 0) := by
  exact rayleigh_sequence_tolerance (fun n => b (i n) (v n)) (fun n => hp (i n) (v n)) (fun n => (hr n).1)

end BMSZ.Theory.Paper.JAMS
