import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Intertwining a polynomial action through its constant term
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Polynomial
open scoped Classical

theorem polynomial_intertwine {k B R S : Type}
    [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R] [Ring S] [Algebra k S]
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (u : B[X] →ₐ[k] R) (ι : B →ₐ[k] S) (q : M →+ N)
    (hc : ∀ b x, q (u (C b) • x) = ι b • q x) (ht : ∀ x, q (u X • x) = 0) :
  ∀ (p : B[X]) (x : M), q (u p • x) = ι (p.eval 0) • q x := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    intro x
    rw [map_add, add_smul, map_add, hp, hr, eval_add, map_add, add_smul]
  | monomial n a =>
    intro x
    rw [← C_mul_X_pow_eq_monomial]
    cases n with
    | zero =>
      rw [pow_zero, mul_one, eval_C, hc]
    | succ n =>
      rw [pow_succ', map_mul, mul_smul, hc, map_mul, mul_smul, ht]
      simp

end BMSZ.AC.Rees
