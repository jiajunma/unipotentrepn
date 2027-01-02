import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The simultaneous error test on the labels already chosen. -/
def rayleighFamily (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V)
    (E : Finset J) (a : J → ℝ) (i : ℕ) (v : V) (δ : ℝ) : Prop :=
  b i v ≤ δ ∧ ∀ k ∈ E, ‖T k i v - a k • v‖ ≤ δ

end BMSZ.Theory.Paper.JAMS
