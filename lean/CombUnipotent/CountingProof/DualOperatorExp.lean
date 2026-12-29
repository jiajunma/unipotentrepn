import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The exponential in the standard complex representation

Use the convergent exponential series of the continuous endomorphism
algebra. The evaluation formula is a series in V. The resulting map is
invertible in every dimension and has the usual addition law for
commuting endomorphisms.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

def operatorExp (X : Module.End ℂ V) : Module.End ℂ V :=
  (Module.End.toContinuousLinearMap (𝕜 := ℂ) V).symm
    (NormedSpace.exp (Module.End.toContinuousLinearMap (𝕜 := ℂ) V X))

theorem operator_series (X : Module.End ℂ V) (x : V) :
    HasSum (fun r : ℕ ↦ (r.factorial : ℂ)⁻¹ • (X^r) x) (operatorExp X x) := by
  let := FiniteDimensional.completeSpace ℂ V
  have h := (ContinuousLinearMap.apply ℂ V x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Module.End.toContinuousLinearMap (𝕜 := ℂ) V X))
  simp only [ContinuousLinearMap.apply_apply, ← map_pow] at h
  exact h

theorem operator_zero : operatorExp (0 : Module.End ℂ V) = 1 := by
  rw [operatorExp, map_zero, NormedSpace.exp_zero, map_one]

theorem operator_add {X Y : Module.End ℂ V} (h : Commute X Y) :
    operatorExp (X+Y) = operatorExp X * operatorExp Y := by
  let := FiniteDimensional.completeSpace ℂ V
  let +nondep : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℂ _
  let a := Module.End.toContinuousLinearMap (𝕜 := ℂ) V
  rw [operatorExp, map_add, NormedSpace.exp_add_of_commute (h.map a), map_mul]
  rfl

theorem operator_inverse (X : Module.End ℂ V) :
    operatorExp X * operatorExp (-X) = 1 := by
  rw [← operator_add (Commute.refl X).neg_right, add_neg_cancel, operator_zero]

def linearExp (X : Module.End ℂ V) : V ≃ₗ[ℂ] V :=
  LinearEquiv.ofLinearMap (operatorExp X) (operatorExp (-X)) (operator_inverse X)
    (by
      change operatorExp (-X) * operatorExp X = 1
      rw [← operator_add (Commute.refl X).neg_left, neg_add_cancel, operator_zero])

theorem linearExp_apply (X : Module.End ℂ V) (x : V) :
    linearExp X x = operatorExp X x := rfl

end BMSZ.Counting.DualGroup
