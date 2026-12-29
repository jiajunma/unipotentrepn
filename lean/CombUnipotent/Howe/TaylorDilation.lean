import CombUnipotent.Howe.TaylorMoments
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Halving a test kernel

Normalized dilation by two acts diagonally on all moments, including
in dimension zero. We use the ambient additive Haar measure.
-/

noncomputable section
namespace BMSZ.Howe.Scale.Taylor
open MeasureTheory
open scoped SchwartzMap ContDiff

variable {n : ℕ} {b : ℝ} {φ ψ : 𝓢(Box n, ℂ)}

theorem halved (hφ : ∀ x, φ x ≠ 0 → ‖x‖ ≤ b) :
    ∃ ψ : 𝓢(Box n, ℂ), (∀ x, ψ x ≠ 0 → ‖x‖ ≤ b) ∧
      ∀ w : List (Fin n), (2:ℂ)^w.length * moment ψ w = moment φ w := by
  let d := Module.finrank ℝ (Box n)
  let f (x : Box n) := (2:ℂ)^d * φ ((2:ℝ) • x)
  have hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ b := by
    intro x hx
    have h := hφ _ (right_ne_zero_of_mul hx)
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
    linarith [norm_nonneg x]
  have hc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Box n) b)
      (fun x hx ↦ by simpa only [Metric.mem_closedBall,dist_zero_right] using hf x hx)
  have hd : ContDiff ℝ ∞ f :=
    contDiff_const.mul ((φ.smooth ⊤).comp (((2:ℝ) • ContinuousLinearMap.id ℝ (Box n)).contDiff))
  refine ⟨hc.toSchwartzMap hd,hf,fun w ↦ ?_⟩
  change (2:ℂ)^w.length * (∫ x, f x * monomial w x) = moment φ w
  have hs := Measure.integral_comp_smul_of_nonneg volume
    (fun x ↦ φ x * monomial w x) (2:ℝ) (hR := by norm_num)
  calc
    _ = (2:ℂ)^d * ∫ x, φ ((2:ℝ) • x) * monomial w ((2:ℝ) • x) := by
      rw [← integral_const_mul,← integral_const_mul]
      congr 1
      funext x
      rw [mono_smul,Complex.ofReal_ofNat]
      dsimp only [f]
      ring
    _ = moment φ w := by
      rw [hs,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_ofNat]
      exact mul_inv_cancel_left₀ (by positivity : (2:ℂ)^d ≠ 0) _

theorem moment_sub (a : ℂ) (hφ : HasCompactSupport φ) (hψ : HasCompactSupport ψ)
    (w : List (Fin n)) :
    moment ((a-1)⁻¹ • (a • ψ - φ)) w = (a-1)⁻¹ * (a * moment ψ w - moment φ w) := by
  change (∫ x, (a-1)⁻¹ * (a * ψ x - φ x) * monomial w x) = _
  simp_rw [mul_assoc,sub_mul,mul_assoc]
  rw [integral_const_mul,integral_sub ((moment_int hψ w).const_mul a) (moment_int hφ w),
    integral_const_mul]
  rfl

end BMSZ.Howe.Scale.Taylor
