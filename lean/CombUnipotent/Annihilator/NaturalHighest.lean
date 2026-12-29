import CombUnipotent.Annihilator.RootStringWeight
import Mathlib.Tactic.Ring

/-! # A dominant integral highest value is natural
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

theorem nonnegative_integral (z : ℂ) (hi : ∃ i : ℤ, z = (i : ℂ)) (hd : ∀ n : ℕ, z ≠ -((n : ℂ) + 1)) :
  ∃ k : ℕ, z = (k : ℂ) := by
  obtain ⟨i, e⟩ := hi
  cases i with
  | ofNat k =>
      exact ⟨k, by simpa using e⟩
  | negSucc n =>
      exact (hd n (by simpa using e)).elim

end BMSZ.Counting.Continuation.AV.StringOperator
