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

/-- A uniform estimate on the first operator gives small output seminorms. -/
theorem rayleigh_sequence_bound (b : ℕ → V → ℝ) (x : ℕ → V) (v : ℕ → V) (K : ℝ) (hp : ∀ i x, 0 ≤ b i x) (hv : Tendsto (fun n : ℕ => b n (v n)) atTop (𝓝 0)) (hK : ∀ᶠ n in atTop, b n (x n) ≤ K * b n (v n)) : Tendsto (fun n : ℕ => b n (x n)) atTop (𝓝 0) := by
  have hK' : Tendsto (fun n : ℕ => K * b n (v n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hv.const_mul K
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK'
    (Eventually.of_forall fun n => hp n (x n)) hK

end BMSZ.Theory.Paper.JAMS
