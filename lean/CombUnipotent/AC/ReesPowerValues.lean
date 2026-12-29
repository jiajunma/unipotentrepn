import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Algebra.Tower

/-! # All parameter powers shift the Laurent coefficients
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k : Type} [Field k] {T X : Type} [AddCommGroup T] [Module k T] [AddCommGroup X] [Module k X]

theorem shift_of_clear (j : T →ₗ[k] (ℤ → X)) (p : T → T)
    (ht : ∀ x i, j (p x) i = j x (i-1)) (x : T) (n : ℕ) :
    ∀ i : ℤ, j (p^[n] x) i = j x (i - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply',ht,ih,show i-1-n = i-(↑(n+1 : ℕ) : ℤ) by omega]

end BMSZ.AC.Rees
