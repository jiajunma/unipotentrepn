import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! # Coefficient tests for a noncommutative filtered polynomial ring -/

namespace BMSZ.AC.Saturation.Rees
open Polynomial
open scoped Classical

theorem coeff_product {k R : Type} [Field k] [Ring R] [Algebra k R] (F : ℕ → Submodule k R)
    (hm : ∀ i j, ∀ a ∈ F i, ∀ b ∈ F j, a*b ∈ F (i+j))
    {p q : Polynomial R} (hp : ∀ n, p.coeff n ∈ F n) (hq : ∀ n, q.coeff n ∈ F n) :
  ∀ n, (p*q).coeff n ∈ F n :=
  by
    intro n
    rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun x hx ↦ ?_
    have hmem := hm x.1 x.2 _ (hp _) _ (hq _)
    rw [Finset.mem_antidiagonal.mp hx] at hmem
    exact hmem

theorem coefficient_insertion {R : Type} [Ring R] (p q : Polynomial R) (n : ℕ) (c : R) :
  (p * monomial n c * q).coeff (p.natDegree + n + q.natDegree) =
        p.leadingCoeff * c * q.leadingCoeff :=
  by
    have hpm : (p * monomial n c).natDegree ≤ p.natDegree + n := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      exact Nat.add_le_add_left (Polynomial.natDegree_monomial_le c (m := n)) _
    calc
      (p * monomial n c * q).coeff (p.natDegree + n + q.natDegree) =
          (p * monomial n c).coeff (p.natDegree + n) * q.coeff q.natDegree := by
        exact Polynomial.coeff_mul_add_eq_of_natDegree_le
          (f := p * monomial n c) (g := q) hpm (le_refl q.natDegree)
      _ = (p.coeff p.natDegree * (monomial n c).coeff n) * q.coeff q.natDegree := by
        exact congrArg (fun x => x * q.coeff q.natDegree)
          (Polynomial.coeff_mul_add_eq_of_natDegree_le
            (f := p) (g := monomial n c) (le_refl p.natDegree)
            (Polynomial.natDegree_monomial_le c (m := n)))
      _ = p.leadingCoeff * c * q.leadingCoeff := by
        simp only [Polynomial.coeff_monomial_same, Polynomial.leadingCoeff]

theorem parameter_image {k R : Type} [Field k] [Ring R] [Algebra k R] (F : ℕ → Submodule k R) (p : Polynomial R) :
  (∃ q : Polynomial R, (∀ n, q.coeff n ∈ F n) ∧ X * q = p) ↔
        p.coeff 0 = 0 ∧ ∀ n, p.coeff (n+1) ∈ F n :=
  by
    constructor
    · rintro ⟨q, hq, rfl⟩
      constructor
      · rw [coeff_X_mul_zero]
      · intro n
        rw [coeff_X_mul]
        exact hq n
    · rintro ⟨h0, hn⟩
      refine ⟨divX p, ?_, ?_⟩
      · intro n
        rw [coeff_divX]
        exact hn n
      · have h := X_mul_divX_add p
        rw [h0, map_zero, add_zero] at h
        exact h

end BMSZ.AC.Saturation.Rees
