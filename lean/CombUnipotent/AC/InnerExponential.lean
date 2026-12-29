import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Operator.Mul

/-! # Realizing the exponential of an adjoint in a Banach algebra -/

noncomputable section
namespace BMSZ.AC.ClassicalOrbit
open NormedSpace ContinuousLinearMap

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]


theorem exp_apply_series (T : A →L[ℂ] A) (y : A) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (T ^ n) y) (exp T y) :=
  (ContinuousLinearMap.apply ℂ A y).hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) T)

theorem exp_left (x y : A) :
    exp (ContinuousLinearMap.mul ℂ A x) y = exp x * y := by
  let L := ContinuousLinearMap.mul ℂ A x
  have h (n : ℕ) : (L^n) y = x^n * y := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_mul]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_assoc]
      change x * (L^n) y = x * (x^n * y)
      rw [ih]
  apply (exp_apply_series L y).unique
  simp_rw [h,← smul_mul_assoc]
  exact (exp_series_hasSum_exp' (𝕂 := ℂ) x).mul_right y

theorem exp_right (x y : A) :
    exp ((ContinuousLinearMap.mul ℂ A).flip x) y = y * exp x := by
  let R := (ContinuousLinearMap.mul ℂ A).flip x
  have h (n : ℕ) : (R^n) y = y * x^n := by
    induction n with
    | zero => rw [pow_zero,pow_zero,mul_one]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ,← mul_assoc]
      change (R^n) y * x = y * x^n * x
      rw [ih]
  apply (exp_apply_series R y).unique
  simp_rw [h,← mul_smul_comm]
  exact (exp_series_hasSum_exp' (𝕂 := ℂ) x).mul_left y

def commutator (x : A) : A →L[ℂ] A :=
  ContinuousLinearMap.mul ℂ A x + (ContinuousLinearMap.mul ℂ A).flip (-x)

theorem exp_inner (x y : A) :
    exp (commutator x) y = exp x * y * exp (-x) := by
  have hc : Commute (ContinuousLinearMap.mul ℂ A x)
      ((ContinuousLinearMap.mul ℂ A).flip (-x)) := by
    apply ContinuousLinearMap.ext
    intro z
    exact (mul_assoc x z (-x)).symm
  have he := exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hc
    ((expSeries_radius_eq_top ℂ (A →L[ℂ] A)).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℂ (A →L[ℂ] A)).symm ▸ edist_lt_top _ _)
  rw [commutator,he]
  change exp (ContinuousLinearMap.mul ℂ A x)
    (exp ((ContinuousLinearMap.mul ℂ A).flip (-x)) y) = _
  rw [exp_left,exp_right,mul_assoc]

/-- On a stable subspace the infinite series agrees with the finite sum even
if the original matrix is not nilpotent. -/
theorem exp_clip {E : Type} [AddCommGroup E] [Module ℂ E] (L : E →ₗ[ℂ] A)
    (x : A) (T : Module.End ℂ E) {N : ℕ} (hn : T^N = 0)
    (ht : ∀ z, L (T z) = x * L z - L z * x) (y : E) :
    L ((∑ i ∈ Finset.range N, ((i.factorial : ℂ)⁻¹) • T^i) y) =
      exp x * L y * exp (-x) := by
  have hh (n : ℕ) : (commutator x ^ n) (L y) = L ((T ^ n) y) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change x * ((commutator x ^ n) (L y)) + ((commutator x ^ n) (L y)) * (-x) =
        L (T ((T ^ n) y))
      rw [ih,ht,mul_neg,sub_eq_add_neg]
  rw [← exp_inner]
  have hs := exp_apply_series (commutator x) (L y)
  simp_rw [hh] at hs
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  refine HasSum.unique (hasSum_sum_of_ne_finset_zero ?_) hs
  intro n hn'
  have hz := pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hn')) hn
  simp [hz]

end BMSZ.AC.ClassicalOrbit
