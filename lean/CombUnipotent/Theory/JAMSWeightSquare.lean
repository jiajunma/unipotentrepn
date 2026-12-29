import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The squared norm and ordered differences of a dominant weight -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Highest
open Finset

theorem ordered_difference {n : ℕ} (μ : Fin n → ℂ) (hd : ∀ i j, i < j → ∃ m : ℕ, μ i - μ j = m)
    (i j : Fin n) (h : i < j) :
    0 ≤ (μ i - μ j).re := by
  obtain ⟨m, hm⟩ := hd i j h
  rw [hm, Complex.natCast_re]
  exact Nat.cast_nonneg m

end BMSZ.Theory.Paper.JAMS.Highest
