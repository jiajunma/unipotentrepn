import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Algebra.Tower

/-! # Reading the shifted image modulo the coefficient kernel
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k : Type} [Field k] {T X : Type} [AddCommGroup T] [Module k T] [AddCommGroup X] [Module k X]

theorem shifted_kernel (j : T →ₗ[k] (ℤ → X)) (p : T → T)
    (ht : ∀ x i, j (p x) i = j x (i-1)) (x : T) :
  (∃ y, ∀ i, j x i = j y (i-1)) ↔ ∃ y, j (x - p y) = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [map_sub, sub_eq_zero]
    funext i
    rw [ht]
    exact hy i
  · rintro ⟨y, hy⟩
    rw [map_sub, sub_eq_zero] at hy
    refine ⟨y, fun i => ?_⟩
    rw [hy, ht]

end BMSZ.AC.Rees
