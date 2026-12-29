import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Homogeneous pieces of a product
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Polynomial
open scoped Classical

variable {k R : Type} [Field k] [Ring R] [Algebra k R]

theorem mono_multiply (B : Subalgebra k R[X]) (p q : R[X])
    (hp : ∀ i, monomial i (p.coeff i) ∈ B)
    (hq : ∀ i, monomial i (q.coeff i) ∈ B) :
  ∀ n, monomial n ((p * q).coeff n) ∈ B := by
  intro n
  rw [Polynomial.coeff_mul, map_sum]
  apply B.sum_mem
  rintro ⟨i, j⟩ hij
  have h : i + j = n := Finset.mem_antidiagonal.mp hij
  simpa only [monomial_mul_monomial, h] using B.mul_mem (hp i) (hq j)

end BMSZ.AC.Rees
