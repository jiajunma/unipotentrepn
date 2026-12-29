import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # The commutator acquires an extra order variable
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Polynomial
open scoped Classical

variable {R : Type} [Ring R]

theorem shift_bracket (x y a z : R) (h : x * y - y * x = a * z) :
  (C x * X) * (C y * X) - (C y * X) * (C x * X) = (X : R[X]) * (C a * (C z * X)) := by
  rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial, C_mul_X_eq_monomial,
    monomial_mul_monomial, monomial_mul_monomial, ← map_sub, h]
  rw [show C a = monomial 0 a from rfl,
    show (X : R[X]) = monomial 1 (1 : R) from rfl,
    monomial_mul_monomial, monomial_mul_monomial, one_mul]

end BMSZ.AC.Rees
