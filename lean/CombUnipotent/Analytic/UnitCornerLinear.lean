import CombUnipotent.Analytic.UnitCorner

/-! # The linear and bracket identities of the corner -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem unit_corner_add {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (x y : R) :
    unitCorner (x + y) = unitCorner x + unitCorner y := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0 <;> simp [unitCorner, hi]
  · simp [unitCorner, hij]

theorem unit_corner_smul {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (t : ℂ) (x : R) :
    unitCorner (t • x) = t • unitCorner x := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i = 0 <;> simp [unitCorner, Matrix.diagonal, hi]
  · simp [unitCorner, Matrix.diagonal, h]

theorem unit_corner_bracket {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (x y : R) :
    unitCorner ⁅x, y⁆ = ⁅unitCorner x, unitCorner y⁆ := by
  change unitCorner (x * y - y * x) =
    unitCorner x * unitCorner y - unitCorner y * unitCorner x
  unfold unitCorner
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_sub]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : i = 0 <;> simp [hi]

end BMSZ.Counting.Analytic
