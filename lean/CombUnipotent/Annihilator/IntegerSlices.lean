import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A transverse direction and infinitely many negative integral slices
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

theorem parallel_slice {V : Type} [AddCommGroup V] [Module ℂ V] (f g : V →ₗ[ℂ] ℂ) (a b : V) (ha : f a = 2) (hb : g b = 2) (he : g a * f b ≠ 4) :
  ∃ d : V, f d = 1 ∧ g d = 0 := by
  refine ⟨(4 - g a * f b)⁻¹ • ((2 : ℂ) • a - g a • b), ?_, ?_⟩
  · have hne : 4 - g a * f b ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    calc
      f ((4 - g a * f b)⁻¹ • ((2 : ℂ) • a - g a • b)) =
          (4 - g a * f b)⁻¹ * (4 - g a * f b) := by
        simp only [map_smul, map_sub, smul_eq_mul, ha]
        ring
      _ = 1 := inv_mul_cancel₀ hne
  · simp only [map_smul, map_sub, smul_eq_mul, hb]
    ring

theorem integer_slices (x : ℂ) (z : ℤ) (k : ℕ) :
  ∃ t : ℕ → ℂ, Function.Injective t ∧ ∀ n, ∃ m r : ℕ, x + t n = -((m : ℂ) + 1) ∧ x + t n - ((k : ℂ) + 1) * z = -((r : ℂ) + 1) := by
  let m : ℕ → ℕ := fun n => n + (k + 1) * (-z).toNat
  let r : ℕ → ℕ := fun n => n + (k + 1) * z.toNat
  let t : ℕ → ℂ := fun n => -((m n : ℂ) + 1) - x
  have hz : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by
    omega
  have hzC : (z.toNat : ℂ) - ((-z).toNat : ℂ) = (z : ℂ) := by
    exact_mod_cast hz
  refine ⟨t, ?_, ?_⟩
  · intro a b hab
    have hma : (m a : ℂ) = (m b : ℂ) := by
      change -((m a : ℂ) + 1) - x = -((m b : ℂ) + 1) - x at hab
      linear_combination -hab
    have hmaN : m a = m b := by
      exact_mod_cast hma
    dsimp [m] at hmaN
    exact Nat.add_right_cancel hmaN
  · intro n
    refine ⟨m n, r n, ?_, ?_⟩
    · dsimp [t]
      ring
    · have hx : x + t n = -((m n : ℂ) + 1) := by
        dsimp [t]
        ring
      rw [hx]
      have hrm : (r n : ℂ) - (m n : ℂ) = ((k : ℂ) + 1) * (z : ℂ) := by
        dsimp [r, m]
        push_cast
        linear_combination ((k : ℂ) + 1) * hzC
      linear_combination hrm

end BMSZ.Counting.Continuation.AV.StringOperator
