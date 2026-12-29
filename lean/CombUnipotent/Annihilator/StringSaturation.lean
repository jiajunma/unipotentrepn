import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Recover every fraction from one vector -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.InverseString
open Module
open scoped Classical

theorem saturate {V : Type} [AddCommGroup V] [Module ℂ V] (F E : End ℂ V) (x : ℕ → V)
    (hs : ∀ n : ℕ, F (x (n+1)) = x n) (c : ℕ → ℂ) (he : ∀ n : ℕ, E (x n) = c n • x (n+1))
    (m : ℕ) (hm : ∀ n : ℕ, m ≤ n → c n ≠ 0)
    (W : Submodule ℂ V) (hf : ∀ y ∈ W, F y ∈ W) (hu : ∀ y ∈ W, E y ∈ W) (hx : x m ∈ W) :
  ∀ n : ℕ, x n ∈ W :=
  by
    have up : ∀ k : ℕ, x (m + k) ∈ W := by
      intro k
      induction k with
      | zero => exact hx
      | succ k ih =>
        have h := hu _ ih
        rw [he] at h
        have h' := W.smul_mem (c (m + k))⁻¹ h
        rw [inv_smul_smul₀ (hm (m + k) (Nat.le_add_right m k))] at h'
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using h'
    have down : ∀ k n : ℕ, n + k = m → x n ∈ W := by
      intro k
      induction k with
      | zero =>
        intro n hn
        rw [Nat.add_zero] at hn
        rw [hn]
        exact hx
      | succ k ih =>
        intro n hn
        have h := hf _ (ih (n + 1) (by omega))
        rw [hs] at h
        exact h
    intro n
    by_cases h : m ≤ n
    · exact (Nat.add_sub_of_le h) ▸ up (n - m)
    · exact down (m - n) n (by omega)

end BMSZ.Counting.Continuation.AV.InverseString
