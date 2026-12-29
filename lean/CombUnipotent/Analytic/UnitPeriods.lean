import CombUnipotent.Analytic.UnitModel

/-! # Commutator operators, powers and the range at the identity -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_exp_zsmul {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] (x : R)
    (m : ℤ) :
    unitExp (m • x) = unitExp x ^ m := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  have hnat (k : ℕ) : unitExp (k • x) = unitExp x ^ k := by
    apply Units.ext
    change NormedSpace.exp (k • x) = ↑(unitExp x ^ k)
    rw [NormedSpace.exp_nsmul]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Units.val_mul, ← ih]
      rfl
  have hneg (y : R) : unitExp (-y) = (unitExp y)⁻¹ := by
    apply Units.ext
    rfl
  cases m with
  | ofNat n =>
    change unitExp ((n : ℤ) • x) = unitExp x ^ (n : ℤ)
    rw [natCast_zsmul, zpow_natCast, hnat]
  | negSucc n =>
    change unitExp (-((n + 1 : ℕ) : ℤ) • x) =
      unitExp x ^ (-((n + 1 : ℕ) : ℤ))
    rw [neg_smul, natCast_zsmul, zpow_neg, zpow_natCast, hneg, hnat]

end BMSZ.Counting.Analytic
