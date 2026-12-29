import CombUnipotent.AC.ReesSubalgebra

/-! # Products, scalars and the parameter test in positive degree -/

namespace BMSZ.AC.Saturation.Rees
open Polynomial BMSZ.AC.Saturation.Rees
open scoped Classical

theorem term_product {k R : Type} [Field k] [Ring R] [Algebra k R] (F : ℕ → Submodule k R)
    [SetLike.GradedMonoid F] (m n : ℕ) (x : F m) (y : F n) :
  term F m x * term F n y =
        term F (m+n) ⟨x.val * y.val,SetLike.mul_mem_graded x.prop y.prop⟩ :=
  by
    apply Subtype.ext
    exact Polynomial.monomial_mul_monomial m n x.val y.val

theorem term_scalar {k R : Type} [Field k] [Ring R] [Algebra k R] (F : ℕ → Submodule k R)
    [SetLike.GradedMonoid F] (c : k) (hc : algebraMap k R c ∈ F 0) :
  term F 0 ⟨algebraMap k R c,hc⟩ = algebraMap k (BMSZ.AC.Saturation.Rees.ring F) c :=
  by
    apply Subtype.ext
    change monomial 0 (algebraMap k R c) = algebraMap k (Polynomial R) c
    rw [Polynomial.monomial_zero_left, Polynomial.algebraMap_apply]

theorem term_succ {k R : Type} [Field k] [Ring R] [Algebra k R] (F : ℕ → Submodule k R)
    [SetLike.GradedMonoid F] (h : Monotone F) (n : ℕ) (x : F (n+1)) :
  term F (n+1) x ∈ (parameter F h).power 1 ↔ x.val ∈ F n :=
  by
    rw [in_parameter F h]
    constructor
    · intro hp
      have hn := hp.2 n
      change (monomial (n + 1) x.val).coeff (n + 1) ∈ F n at hn
      simpa only [coeff_monomial_same] using hn
    · intro hx
      constructor
      · change (monomial (n + 1) x.val).coeff 0 = 0
        exact coeff_monomial_of_ne x.val (Nat.zero_ne_add_one n)
      · intro i
        by_cases hi : i = n
        · subst i
          change (monomial (n + 1) x.val).coeff (n + 1) ∈ F n
          rw [coeff_monomial_same]
          exact hx
        · have hne : i + 1 ≠ n + 1 := by omega
          change (monomial (n + 1) x.val).coeff (i + 1) ∈ F i
          rw [coeff_monomial_of_ne x.val hne]
          exact (F i).zero_mem

end BMSZ.AC.Saturation.Rees
