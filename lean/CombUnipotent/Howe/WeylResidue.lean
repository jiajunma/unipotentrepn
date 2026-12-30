import CombUnipotent.Howe.WeylContinuation

/-! # Dividing by the vanishing coroot factors along the rho line -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical
set_option maxHeartbeats 900000

variable {D : LieData} {B : Flag D}

namespace Flag.Roots
variable (R : B.Roots)

open Polynomial

/-- Number of positive coroots vanishing at the parameter. -/
def wallOrder (η : B.Weight) : ℕ :=
  (Finset.univ.filter fun a : R.positive ↦ η (R.coroot a.val) = 0).card

/-- Remove exactly one deformation variable from each vanishing factor. -/
def residualProduct (η : B.Weight) : ℂ[X] :=
  ∏ a : R.positive,
    if η (R.coroot a.val) = 0 then C (R.rho (R.coroot a.val))
    else C (η (R.coroot a.val)) + X * C (R.rho (R.coroot a.val))

theorem residual_nonzero (η : B.Weight) : (R.residualProduct η).eval 0 ≠ 0 := by
  rw [residualProduct,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro a _
  split_ifs with h
  · rw [eval_C]
    exact R.rho_regular _ a.prop
  rw [eval_add,eval_mul,eval_C,eval_X,zero_mul,add_zero]
  exact h

theorem factor_product (η : B.Weight) (t : ℂ) :
    R.corootProduct (η + t • R.rho) = t ^ R.wallOrder η * (R.residualProduct η).eval t := by
  have he : t ^ R.wallOrder η =
      ∏ a : R.positive, if η (R.coroot a.val) = 0 then t else 1 := by
    rw [← Finset.prod_filter,Finset.prod_const]
    rfl
  rw [he,residualProduct,eval_prod,← Finset.prod_mul_distrib,corootProduct]
  apply Finset.prod_congr rfl
  intro a _
  rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  split_ifs with h
  · rw [h,zero_add,eval_C]
  rw [one_mul,eval_add,eval_C,eval_mul,eval_X,eval_C]

/-- The coefficient at the first possible order of the numerator.
The numerator itself may vanish to higher order. -/
theorem coefficient_quotient {p q u : ℂ[X]} {c : ℂ} {m : ℕ}
    (hc : c ≠ 0) (hu : u.eval 0 ≠ 0)
    (he : ∀ t : ℂ, p.eval t * c = q.eval t * (t ^ m * u.eval t)) :
    (∀ j < m, p.coeff j = 0) ∧ q.eval 0 = p.coeff m * c / u.eval 0 := by
  have h : p * C c = X ^ m * (q * u) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro t _
    change eval t _ = eval t _
    rw [eval_mul,eval_C,eval_mul,eval_pow,eval_X,eval_mul,he,mul_left_comm]
  have h' (j : ℕ) := congrArg (fun a : ℂ[X] ↦ a.coeff j) h
  constructor
  · intro j hj
    specialize h' j
    simp only [coeff_mul_C,coeff_X_pow_mul',if_neg (not_le.mpr hj)] at h'
    exact (mul_eq_zero.mp h').resolve_right hc
  specialize h' m
  simp only [coeff_mul_C,coeff_X_pow_mul',le_refl,if_true,Nat.sub_self,
    coeff_zero_eq_eval_zero,eval_mul] at h'
  exact (eq_div_iff hu).mpr h'.symm

end Flag.Roots

end BMSZ.Counting.Continuation.AV
