import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The fixed-radius estimate at radius two to the power n with cost two to the power m. -/
def dyadicTest (p L : V → ℝ) (n m : ℕ) : Prop :=
  ∀ v : V, L v ≤ (2 : ℝ)^n * ‖v‖ → ‖v‖ ≤ (2 : ℝ)^m * p v

/-- All radii, with one polynomial cost independent of the vector. -/
def polynomialTest (p L : V → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ B : ℕ, ∀ R : ℝ, 1 ≤ R → ∀ v : V,
    L v ≤ R * ‖v‖ → ‖v‖ ≤ C * R^B * p v

end BMSZ.Theory.Paper.JAMS
