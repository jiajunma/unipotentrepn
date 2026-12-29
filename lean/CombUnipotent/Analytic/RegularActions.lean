import CombUnipotent.Analytic.UnitModel

/-! # The two regular actions and the exponential of their difference -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem leftOp_product {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (x y : R) :
    leftOp (x * y) = leftOp x * leftOp y := by
  apply ContinuousLinearMap.ext
  intro v
  exact mul_assoc x y v

theorem rightOp_product {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (x y : R) :
    rightOp (x * y) = rightOp y * rightOp x := by
  apply ContinuousLinearMap.ext
  intro v
  exact (mul_assoc v x y).symm

theorem leftOp_pow {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (x v : R) (n : ℕ) :
    (leftOp x ^ n) v = x ^ n * v := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [pow_succ' (leftOp x), pow_succ' x]
      change x * ((leftOp x ^ n) v) = (x * x ^ n) * v
      rw [ih]
      exact (mul_assoc x (x ^ n) v).symm

theorem rightOp_pow {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (x v : R) (n : ℕ) :
    (rightOp x ^ n) v = v * x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]
    rfl
  | succ n ih =>
    rw [pow_succ' (rightOp x), pow_succ x]
    change (rightOp x ^ n) v * x = v * (x ^ n * x)
    rw [ih, mul_assoc]

theorem regular_commute {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (x y : R) :
    Commute (leftOp x) (rightOp y) := by
  change leftOp x * rightOp y = rightOp y * leftOp x
  apply ContinuousLinearMap.ext
  intro v
  exact (mul_assoc x v y).symm

theorem regular_exponential_split {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (x y : R) :
    NormedSpace.exp (leftOp x - rightOp y) = NormedSpace.exp (leftOp x) * NormedSpace.exp (rightOp (-y)) := by
  letI : NormedAlgebra ℚ (R →L[ℂ] R) :=
    NormedAlgebra.restrictScalars ℚ ℂ (R →L[ℂ] R)
  have hc : Commute (leftOp x) (rightOp (-y)) := by
    show leftOp x * rightOp (-y) = rightOp (-y) * leftOp x
    apply ContinuousLinearMap.ext
    intro v
    exact (mul_assoc x v (-y)).symm
  have hn : -rightOp y = rightOp (-y) := by
    apply ContinuousLinearMap.ext
    intro v
    change -(v * y) = v * (-y)
    exact (mul_neg v y).symm
  rw [sub_eq_add_neg, hn]
  apply NormedSpace.exp_add_of_commute
  exact hc

end BMSZ.Counting.Analytic
