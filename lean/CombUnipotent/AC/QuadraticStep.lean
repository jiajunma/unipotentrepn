import CombUnipotent.AC.RightMembership

/-! # Multiplication of simultaneous Rees representatives by a letter

A PBW letter has degree one and its image has degree two. Multiplication
in the second algebra can go in either direction. Only its special fibre
is required to commute.
-/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Polynomial Saturation.Rees
open scoped Classical

variable {k R D : Type} [Field k] [Ring R] [Algebra k R] [Ring D] [Algebra k D]
  (F : ℕ → Submodule k D) [SetLike.GradedMonoid F] (h : Monotone F)
  (comm : ∀ x y : Reduction F h, x * y = y * x)
  (ψ : R →ₗ[k] D)
  (prod : (∀ a b, ψ (a*b) = ψ a * ψ b) ∨ (∀ a b, ψ (a*b) = ψ b * ψ a))

private theorem low_right (q : Polynomial D) (x : D) (i : ℕ) (hi : i < 2) :
    (q * monomial 2 x).coeff i = 0 := by
  rw [← C_mul_X_pow_eq_monomial,← mul_assoc,coeff_mul_X_pow',ite_eq_right (not_le.mpr hi)]

private theorem low_left (q : Polynomial D) (x : D) (i : ℕ) (hi : i < 2) :
    (monomial 2 x * q).coeff i = 0 := by
  rw [← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul',
    ite_eq_right (not_le.mpr hi),mul_zero]

include prod comm in
/-- The even coefficients still agree after the step, and every odd
coefficient of the quadratic representative remains zero. -/
theorem quadratic_step (x : R) (hx : ψ x ∈ F 2) (u : Polynomial R) (v : ring F)
    (even : ∀ i, v.val.coeff (2*i) = ψ (u.coeff i))
    (odd : ∀ i, v.val.coeff (2*i+1) = 0) :
    ∃ v' : ring F, quotient F h v' = quotient F h v * symbol F h 2 ⟨ψ x,hx⟩ ∧
      (∀ i, v'.val.coeff (2*i) = ψ ((u * monomial 1 x).coeff i)) ∧
      ∀ i, v'.val.coeff (2*i+1) = 0 := by
  let t := term F 2 ⟨ψ x,hx⟩
  have ht : t.val = monomial 2 (ψ x) := rfl
  have h0 : (u * monomial 1 x).coeff 0 = 0 := by
    rw [mul_coeff_zero,coeff_monomial_of_ne x (by decide : 0 ≠ 1),mul_zero]
  rcases prod with m | m
  · refine ⟨v*t,map_mul _ _ _,?_,?_⟩
    · rintro (_|i)
      · rw [Subalgebra.coe_mul,ht,h0,map_zero]
        exact low_right _ _ _ (by decide)
      rw [Subalgebra.coe_mul,ht,Nat.mul_succ,coeff_mul_monomial,even,coeff_mul_monomial,m]
    · rintro (_|i)
      · rw [Subalgebra.coe_mul,ht]
        exact low_right _ _ _ (by decide)
      rw [Subalgebra.coe_mul,ht,show 2*(i+1)+1 = 2*i+1+2 by omega,
        coeff_mul_monomial,odd,zero_mul]
  · refine ⟨t*v,(map_mul _ _ _).trans (comm _ _),?_,?_⟩
    · rintro (_|i)
      · rw [Subalgebra.coe_mul,ht,h0,map_zero]
        exact low_left _ _ _ (by decide)
      rw [Subalgebra.coe_mul,ht,Nat.mul_succ,coeff_monomial_mul,even,coeff_mul_monomial,m]
    · rintro (_|i)
      · rw [Subalgebra.coe_mul,ht]
        exact low_left _ _ _ (by decide)
      rw [Subalgebra.coe_mul,ht,show 2*(i+1)+1 = 2*i+1+2 by omega,
        coeff_monomial_mul,odd,mul_zero]

end BMSZ.AC.IdealTransfer
