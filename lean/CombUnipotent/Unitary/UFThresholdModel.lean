import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Old errors can be made small at arbitrarily large indices on unit vectors. -/
def rayleighAttainable (R : ℕ → V → ℝ → Prop) : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ (i : ℕ) (v : V), k ≤ i ∧ ‖v‖ = 1 ∧ R i v δ

/-- Eventual upper bounds for expectations with a fixed positive tolerance. -/
def rayleighBounds (T : ℕ → V →ₗ[ℝ] V) (R : ℕ → V → ℝ → Prop) : Set ℝ :=
  {b | ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧
    ∀ i, m ≤ i → ∀ v, ‖v‖ = 1 → R i v δ → ⟪T i v, v⟫_ℝ ≤ b}

end BMSZ.Theory.Paper.JAMS
