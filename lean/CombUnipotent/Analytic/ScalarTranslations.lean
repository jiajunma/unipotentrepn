import CombUnipotent.Analytic.UnitGeometry
import CombUnipotent.Analytic.RegularActions
import CombUnipotent.Analytic.UnitConjugation
import CombUnipotent.Analytic.UnitLines
import CombUnipotent.Analytic.UnitLocal
import CombUnipotent.Analytic.UnitPeriods

/-! # Central shifts and the commutator action -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem scalar_translation_bracket {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (x y : R) (z : ℂ) :
    ⁅x + algebraMap ℂ R z, y⁆ = ⁅x, y⁆ := by
  change (x + algebraMap ℂ R z) * y - y * (x + algebraMap ℂ R z) = x * y - y * x
  rw [add_mul, mul_add, Algebra.commutes z y]
  abel

theorem scalar_translation_sign {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (x : R) :
    unitExp (x + algebraMap ℂ R (π * Complex.I)) = -unitExp x := by
  rw [unit_exp_add (Algebra.commutes _ _).symm]
  apply Units.ext
  rw [Units.val_mul, unit_exp_scalar, Complex.exp_pi_mul_I]
  simp

theorem scalar_exp_half_period {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (n : ℤ) :
    (↑(unitExp (algebraMap ℂ R (n * (π * Complex.I)))) : R) = (↑((-1 : Rˣ) ^ n) : R) := by
  rw [unit_exp_scalar, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  cases n with
  | ofNat n =>
    simp [Int.ofNat_eq_natCast, Units.val_pow_eq_pow_val]
  | negSucc n =>
    have h : (-1 : Rˣ)⁻¹ = -1 := by
      apply inv_eq_of_mul_eq_one_right
      simp
    simp only [zpow_negSucc, ← inv_pow, h, inv_neg, inv_one]
    simp [Units.val_pow_eq_pow_val]

theorem commutator_line_split {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (t : ℂ) (x : R) :
    NormedSpace.exp (t • (leftOp x - rightOp x)) = NormedSpace.exp (leftOp (t • x)) * NormedSpace.exp (rightOp (-(t • x))) := by
  rw [smul_sub]
  have hl : t • leftOp x = leftOp (t • x) := by
    unfold leftOp
    rw [map_smul]
  have hr : t • rightOp x = rightOp (t • x) := by
    unfold rightOp
    rw [map_smul]
  rw [hl, hr]
  exact regular_exponential_split (t • x) (t • x)

end BMSZ.Counting.Analytic
