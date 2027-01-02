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

/-- One strictly increasing subsequence retains all limits. -/
theorem rayleigh_sequence_increase (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (F : Finset J) (a : J → ℝ) (i : ℕ → ℕ) (v : ℕ → V) (hi : ∀ n, n ≤ i n) (hv : ∀ n, ‖v n‖ = 1) (hb : Tendsto (fun n : ℕ => b (i n) (v n)) atTop (𝓝 0)) (he : (∀ j ∈ F, Tendsto (fun n : ℕ => T j (i n) (v n) - a j • v n) atTop (𝓝 0))) : ∃ (k : ℕ → ℕ) (u : ℕ → V), StrictMono k ∧ Tendsto k atTop atTop ∧ (∀ n, ‖u n‖ = 1) ∧ Tendsto (fun n : ℕ => b (k n) (u n)) atTop (𝓝 0) ∧ (∀ j ∈ F, Tendsto (fun n : ℕ => T j (k n) (u n) - a j • u n) atTop (𝓝 0)) := by
  obtain ⟨φ, hφ, hk⟩ := Filter.strictMono_subseq_of_id_le hi
  refine ⟨i ∘ φ, v ∘ φ, hk, hk.tendsto_atTop, ?_, ?_, ?_⟩
  · intro n
    exact hv (φ n)
  · exact hb.comp hφ.tendsto_atTop
  · intro j hj
    exact (he j hj).comp hφ.tendsto_atTop

end BMSZ.Theory.Paper.JAMS
