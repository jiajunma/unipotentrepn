import CombUnipotent.Analytic.UnitModel

/-! # Commutator operators, powers and the range at the identity -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem commutator_operator {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R]
    (x : R) :
    LinearMap.toContinuousLinearMap (toEnd ℂ R R x) = leftOp x - rightOp x := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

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

theorem unit_exp_full {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] :
    Set.range (unitExp : R → Rˣ) ∈ 𝓝 (1 : Rˣ) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  have h : HasStrictFDerivAt (NormedSpace.exp : R → R)
      (↑(ContinuousLinearEquiv.refl ℂ R) : R →L[ℂ] R) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℂ)
  have hr : Set.range (NormedSpace.exp : R → R) ∈ 𝓝 (1 : R) := by
    rw [← NormedSpace.exp_zero, ← h.map_nhds_eq_of_equiv]
    exact Filter.range_mem_map
  have hcont : Tendsto (Units.val : Rˣ → R) (𝓝 (1 : Rˣ)) (𝓝 (1 : R)) :=
    (Units.continuous_val : Continuous (Units.val : Rˣ → R)).tendsto (1 : Rˣ)
  refine Filter.mem_of_superset (hcont.eventually hr) ?_
  rintro u ⟨x, hx⟩
  exact ⟨x, Units.ext hx⟩

end BMSZ.Counting.Analytic
