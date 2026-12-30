import CombUnipotent.AC.ReesReduction

/-! # Tests on coefficients in a filtered right ideal -/

namespace BMSZ.AC.IdealTransfer
open Polynomial BMSZ.AC.Saturation.Rees
open scoped Classical

theorem right_product_coeff {D : Type} [Ring D] (H : Submodule Dᵐᵒᵖ D) {p : Polynomial D} (hp : ∀ i, p.coeff i ∈ H)
    (q : Polynomial D) (i : ℕ) :
  (p*q).coeff i ∈ H :=
  by
    rw [Polynomial.coeff_mul]
    apply Submodule.sum_mem
    intro z hz
    simpa using H.smul_mem (MulOpposite.op (q.coeff z.2)) (hp z.1)

theorem equal_reduction_coeff {k D : Type} [Field k] [Ring D] [Algebra k D] (F : ℕ → Submodule k D)
    [SetLike.GradedMonoid F] (h : Monotone F) (p q : ring F) :
  quotient F h p = quotient F h q ↔
        p.val.coeff 0 = q.val.coeff 0 ∧ ∀ i, p.val.coeff (i+1) - q.val.coeff (i+1) ∈ F i :=
  by
    rw [← sub_eq_zero, ← map_sub, quotient_coeff]
    simp only [Subalgebra.coe_sub, Polynomial.coeff_sub, sub_eq_zero]

theorem finite_representative {D : Type} [Ring D] (H : Submodule Dᵐᵒᵖ D) (p : Polynomial D)
    (q : ℕ → D) (hq : ∀ i, q i ∈ H) (hz : ∀ i, p.coeff i = 0 → q i = 0) :
  ∃ r : Polynomial D, (∀ i, r.coeff i = q i) ∧ ∀ i, r.coeff i ∈ H :=
  by
    classical
    have hr : ∀ i, (∑ j ∈ p.support, Polynomial.monomial j (q j)).coeff i = q i := by
      intro i
      rw [Polynomial.finsetSum_coeff]
      by_cases hi : i ∈ p.support
      · calc
          (∑ j ∈ p.support, (Polynomial.monomial j (q j)).coeff i)
              = (Polynomial.monomial i (q i)).coeff i := by
                refine Finset.sum_eq_single i ?_ ?_
                · intro j hj hji
                  simp [Polynomial.coeff_monomial_apply, hji, Ne.symm hji]
                · intro hnot
                  exact (hnot hi).elim
          _ = q i := by
            simp [Polynomial.coeff_monomial_apply]
      · have hpi : p.coeff i = 0 := by
          by_contra hne
          exact hi (Polynomial.mem_support_iff.mpr hne)
        have hqi : q i = 0 := hz i hpi
        calc
          (∑ j ∈ p.support, (Polynomial.monomial j (q j)).coeff i) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro j hj
            have hji : j ≠ i := by
              intro h
              subst j
              exact hi hj
            simp [Polynomial.coeff_monomial_apply, hji, Ne.symm hji]
          _ = q i := hqi.symm
    refine ⟨∑ j ∈ p.support, Polynomial.monomial j (q j), hr, ?_⟩
    intro i
    rw [hr i]
    exact hq i

end BMSZ.AC.IdealTransfer
