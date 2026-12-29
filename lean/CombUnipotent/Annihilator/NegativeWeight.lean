import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The shifted negative parameter is outside the finite string range
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

theorem negative_weight (k j : ℕ) :
  -((k : ℂ) + 1) - 1 ≠ (j : ℂ) := by
  intro h
  have hz : (k : ℂ) + (j : ℂ) + 2 = 0 := by
    linear_combination -h
  have hn : k + j + 2 = 0 := by
    exact_mod_cast hz
  omega

end BMSZ.Counting.Continuation.AV.StringOperator
