import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import CombUnipotent.Unitary.UFSelectionModel
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Classical Topology InnerProductSpace

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One unit witness at each reciprocal tolerance. -/
theorem rayleigh_sequence_witness
    (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (F : Finset J) (a : J → ℝ)
    (h : rayleighAttainable (rayleighFamily b T F a)) :
    ∃ (i : ℕ → ℕ) (v : ℕ → V),
      (∀ n, n ≤ i n) ∧ (∀ n, ‖v n‖ = 1) ∧
        ∀ n, (rayleighFamily b T F a) (i n) (v n) (1 / ((n : ℝ) + 1)) := by
  have hn : ∀ n : ℕ, ∃ (i : ℕ) (v : V), n ≤ i ∧ ‖v‖ = 1 ∧
      (rayleighFamily b T F a) i v (1 / ((n : ℝ) + 1)) := by
    intro n
    exact h n _ (by positivity)
  choose i v hi hv hr using hn
  exact ⟨i, v, hi, hv, hr⟩

end BMSZ.Theory.Paper.JAMS
