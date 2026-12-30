import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A derivative under a compact integral and a translated cutoff -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Filter Topology MeasureTheory

theorem haar_shift_cutoff {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (s u : G → ℝ) (h : G) :
    (∫ g, s g ^ 2 * u (h * g) ∂μ) = ∫ g, s (h⁻¹ * g) ^ 2 * u g ∂μ := by
  simpa only [inv_mul_cancel_left] using
    (integral_mul_left_eq_self (μ := μ)
      (fun g => s (h⁻¹ * g) ^ 2 * u g) h)

theorem cutoff_error_factor (w s C u t b : ℝ)
    (h : |t⁻¹ * b| ≤ 2 * C * s * w + |t| * (C ^ 2 * w ^ 2)) :
    |t⁻¹ * (b * u)| ≤ 2 * C * (s * w * |u|) + |t| * (C ^ 2 * w ^ 2 * |u|) := by
  calc
    |t⁻¹ * (b * u)| = |t⁻¹ * b| * |u| := by rw [← mul_assoc, abs_mul]
    _ ≤ (2 * C * s * w + |t| * (C ^ 2 * w ^ 2)) * |u| :=
      mul_le_mul_of_nonneg_right h (abs_nonneg u)
    _ = 2 * C * (s * w * |u|) + |t| * (C ^ 2 * w ^ 2 * |u|) := by ring

end BMSZ.Theory.Paper.JAMS.Minimal
