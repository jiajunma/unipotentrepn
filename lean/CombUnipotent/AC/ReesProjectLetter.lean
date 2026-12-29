import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Homogeneous pieces of one monomial
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Polynomial
open scoped Classical

variable {k R : Type} [Field k] [Ring R] [Algebra k R]

theorem mono_of_letter (B : Subalgebra k R[X]) (d : ℕ) (a : R) (h : monomial d a ∈ B) :
  ∀ n, monomial n ((monomial d a).coeff n) ∈ B := by
  intro n
  by_cases hnd : n = d
  · subst n
    rw [coeff_monomial_same]
    exact h
  · have hc : (monomial d a).coeff n = 0 := by
      simp [coeff_monomial, hnd]
    rw [hc,map_zero]
    exact B.zero_mem

end BMSZ.AC.Rees
