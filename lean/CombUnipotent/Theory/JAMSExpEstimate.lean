import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exponential comparison and affine remainders -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Set Filter Topology

theorem integrate_growth (f g : ℝ → ℂ) (a C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (hd : ∀ s, HasDerivAt f (g s) s) (hg : ∀ t, 0 ≤ t → ‖g t‖ ≤ C * Real.exp (a * t)) (t : ℝ)
    (ht : 0 ≤ t) :
    ‖f t‖ ≤ (‖f 0‖ + C / a) * Real.exp (a * t) := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := f) (f' := g) (a := 0) (b := t)
    (B := fun s => (‖f 0‖ + C / a) * Real.exp (a * s))
    (B' := fun s => (‖f 0‖ * a + C) * Real.exp (a * s))
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt)
    ?_ ?_ ?_ ⟨ht, le_rfl⟩
  · simp only [mul_zero, Real.exp_zero, mul_one]
    have hCa : 0 ≤ C / a := div_nonneg hC ha.le
    linarith
  · intro s
    convert (((hasDerivAt_id' s).const_mul a).exp.const_mul (‖f 0‖ + C / a)) using 1 <;>
      field_simp [ha.ne'] <;> ring
  · intro s hs
    refine (hg s hs.1).trans ?_
    apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos (a * s)))
    have hna : 0 ≤ ‖f 0‖ * a := mul_nonneg (norm_nonneg _) ha.le
    linarith

theorem exponential_decay (a C : ℝ) (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ C * Real.exp (-a * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => a * t) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    rw [eventually_atTop]
    refine ⟨b / a, fun t ht => ?_⟩
    have hmul := mul_le_mul_of_nonneg_left ht ha.le
    have hba : a * (b / a) = b := by
      field_simp [ha.ne']
    rw [hba] at hmul
    exact hmul
  have h2 : Tendsto (fun t : ℝ => Real.exp (-(a * t))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h3 := h2.const_mul C
  simpa only [neg_mul, mul_zero] using h3

theorem scaled_difference (z u v : ℂ) (a b : ℝ) (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    ‖4 * z * u - 4 * v‖ ≤ 4 * ‖z‖ * a + 4 * b := by
  calc
    ‖4 * z * u - 4 * v‖ ≤ ‖4 * z * u‖ + ‖4 * v‖ := norm_sub_le _ _
    _ ≤ 4 * ‖z‖ * a + 4 * b := by
      have h₄ : ‖(4 : ℂ)‖ = (4 : ℝ) := by norm_num
      simp only [norm_mul, h₄]
      exact add_le_add
        (mul_le_mul_of_nonneg_left hu (by positivity))
        (mul_le_mul_of_nonneg_left hv (by positivity))

end BMSZ.Theory.Paper.JAMS.RankTwo
