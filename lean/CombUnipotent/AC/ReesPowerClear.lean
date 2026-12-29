import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Algebra.Tower

/-! # Power torsion vanishes in Laurent coefficients
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k : Type} [Field k] {T X : Type} [AddCommGroup T] [Module k T] [AddCommGroup X] [Module k X]

theorem power_clear (j : T →ₗ[k] (ℤ → X)) (p : T → T)
    (ht : ∀ x i, j (p x) i = j x (i-1)) (x : T) (n : ℕ)
    (h : j (p^[n] x) = 0) :
  j x = 0 := by
  induction n generalizing x with
  | zero =>
      simpa using h
  | succ n ih =>
      have hx : j (p^[n] (p x)) = 0 := by
        rw [← Function.iterate_succ_apply]
        exact h
      have hpx : j (p x) = 0 := ih (p x) hx
      funext i
      have hi := congrFun hpx (i + 1)
      rw [ht] at hi
      simpa using hi

end BMSZ.AC.Rees
