import CombUnipotent.CountingProof.DualOperatorExp
import Mathlib.Algebra.Lie.SkewAdjoint

/-! # Pairing the two exponentials of adjoint operators

Only bilinearity is needed for this calculation. Apply each partial
evaluation of the form to the convergent vector series. For a skew
operator the opposite exponential is its inverse, so the exponential
preserves the form.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open LinearMap

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

variable {B : LinearMap.BilinForm ℂ V} {X Y : Module.End ℂ V}

omit [FiniteDimensional ℂ V] in
theorem adjoint_powers (h : B.IsAdjointPair B X Y) (r : ℕ) :
    B.IsAdjointPair B (X^r : Module.End ℂ V) (Y^r : Module.End ℂ V) := by
  induction r with
  | zero => exact fun _ _ ↦ rfl
  | succ r ih =>
    rw [pow_succ', pow_succ Y]
    exact h.mul ih

theorem exp_adjoint (h : B.IsAdjointPair B X Y) (x y : V) :
    B (linearExp X x) y = B x (linearExp Y y) := by
  have hl := (LinearMap.toContinuousLinearMap (B.flip y)).hasSum (operator_series X x)
  have hr := (LinearMap.toContinuousLinearMap (B x)).hasSum (operator_series Y y)
  have hp (r : ℕ) : B.flip y ((X^r) x) = B x ((Y^r) y) := adjoint_powers h r x y
  simp only [LinearMap.coe_toContinuousLinearMap', map_smul, hp] at hl hr
  exact hl.unique hr

theorem exp_preserves (h : B.IsSkewAdjoint X) (x y : V) :
    B (linearExp X x) (linearExp X y) = B x y := by
  rw [exp_adjoint (X := X) (Y := -X) h]
  exact congrArg (B x) ((linearExp X).symm_apply_apply y)

end BMSZ.Counting.DualGroup
