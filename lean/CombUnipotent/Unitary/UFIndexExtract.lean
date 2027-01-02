import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import CombUnipotent.Unitary.UFIndexWitness
import CombUnipotent.Unitary.UFIndexIncrease
import CombUnipotent.Unitary.UFIndexSeminorm
import CombUnipotent.Unitary.UFIndexError
import CombUnipotent.Unitary.UFSelectionModel
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Classical Topology InnerProductSpace

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Attainability gives simultaneous limits on a strictly increasing sequence. -/
theorem rayleigh_sequence_extract (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (F : Finset J) (a : J → ℝ) (hp : ∀ i x, 0 ≤ b i x) (h : rayleighAttainable (rayleighFamily b T F a)) : ∃ (k : ℕ → ℕ) (u : ℕ → V), StrictMono k ∧ Tendsto k atTop atTop ∧ (∀ n, ‖u n‖ = 1) ∧ Tendsto (fun n : ℕ => b (k n) (u n)) atTop (𝓝 0) ∧ (∀ j ∈ F, Tendsto (fun n : ℕ => T j (k n) (u n) - a j • u n) atTop (𝓝 0)) := by
  obtain ⟨i, v, hi, hv, hr⟩ := rayleigh_sequence_witness b T F a h
  exact rayleigh_sequence_increase b T F a i v hi hv
    (rayleigh_sequence_seminorm b T F a i v hp hr)
    (fun j hj => rayleigh_sequence_error b T F a i v hr j hj)

end BMSZ.Theory.Paper.JAMS
