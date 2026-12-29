import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Orthogonality of polynomial coefficient projections
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Polynomial
open scoped Classical

variable {R : Type} [Ring R]

theorem project_diagonal (p : R[X]) (i j : ℕ) :
  monomial i ((monomial j (p.coeff j)).coeff i) = if i = j then monomial j (p.coeff j) else 0 := by
  classical
  by_cases h : i = j
  · subst i
    simp
  · have h' : j ≠ i := Ne.symm h
    simp [coeff_monomial, h, h']

end BMSZ.AC.Rees
