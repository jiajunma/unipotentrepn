import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Scalar derivatives and the square of a truncated weight -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Filter Topology
open scoped ComplexConjugate

theorem diagonal_derivative (f a b : ℝ → ℝ → ℂ)
    (h₁ : ∀ s t, HasDerivAt (fun x ↦ f x t) (a s t) s)
    (h₂ : ∀ s t, HasDerivAt (fun y ↦ f s y) (b s t) t) (ha : Continuous (Function.uncurry a))
    (hb : Continuous (Function.uncurry b)) (x : ℝ) :
    HasDerivAt (fun t ↦ f t t) (a x x + b x x) x := by
  have h := hasStrictFDerivAt_uncurry_coprod
    (u := (x, x)) (f := f)
    (f₁ := fun s t ↦ ContinuousLinearMap.toSpanSingleton ℝ (a s t))
    (f₂ := fun s t ↦ ContinuousLinearMap.toSpanSingleton ℝ (b s t))
    (Filter.Eventually.of_forall fun v ↦ (h₁ v.1 v.2).hasFDerivAt)
    (Filter.Eventually.of_forall fun v ↦ (h₂ v.1 v.2).hasFDerivAt)
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℂ).continuous.comp ha).continuousAt
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℂ).continuous.comp hb).continuousAt
  have he := h.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (t, t)) x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_id' x))
  change HasDerivAt (fun t ↦ f t t)
    ((ContinuousLinearMap.toSpanSingleton ℝ (a x x)) 1 +
      (ContinuousLinearMap.toSpanSingleton ℝ (b x x)) 1) x at he
  simpa using he

theorem positive_part_difference (u v d : ℝ) :
    |max (v - d) 0 - max (u - d) 0| ≤ |v - u| := by
  have hp := le_abs_self (v - u)
  have hn := neg_le_abs (v - u)
  rw [abs_le]
  by_cases hu : u ≤ d
  · rw [max_eq_right (sub_nonpos.mpr hu)]
    by_cases hv : v ≤ d
    · rw [max_eq_right (sub_nonpos.mpr hv)]
      constructor <;> linarith
    · rw [max_eq_left (sub_nonneg.mpr (not_le.mp hv).le)]
      constructor <;> linarith
  · rw [max_eq_left (sub_nonneg.mpr (not_le.mp hu).le)]
    by_cases hv : v ≤ d
    · rw [max_eq_right (sub_nonpos.mpr hv)]
      constructor <;> linarith
    · rw [max_eq_left (sub_nonneg.mpr (not_le.mp hv).le)]
      constructor <;> linarith

theorem cutoff_slope_bound {u s C t x : ℝ} (ht : t ≠ 0)
    (h : |x| ≤ 2 * (C * |t| * u) * s + (C * |t| * u) ^ 2) :
    |t⁻¹ * x| ≤ 2 * C * s * u + |t| * (C ^ 2 * u ^ 2) := by
  rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr ht)]
  convert h using 1 <;> ring

theorem slope_limit_norm {f : ℝ → ℝ} {y M R : ℝ} (hf : HasDerivAt f y 0)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t⁻¹ * (f t - f 0)| ≤ M + |t| * R) :
    |y| ≤ M := by
  have hlim : Tendsto (fun t : ℝ => t⁻¹ * (f t - f 0)) (𝓝[≠] 0) (𝓝 y) := by
    simpa [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hf)
  have hlim_abs : Tendsto (fun t : ℝ => |t⁻¹ * (f t - f 0)|) (𝓝[≠] 0) (𝓝 |y|) := by
    exact hlim.abs
  have hr : Tendsto (fun t : ℝ => M + |t| * R) (𝓝[≠] 0) (𝓝 M) := by
    have hc : Continuous (fun t : ℝ => M + |t| * R) :=
      continuous_const.add (continuous_abs.mul continuous_const)
    have hv := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    simpa using hv
  exact le_of_tendsto_of_tendsto hlim_abs hr h

end BMSZ.Theory.Paper.JAMS.Minimal
