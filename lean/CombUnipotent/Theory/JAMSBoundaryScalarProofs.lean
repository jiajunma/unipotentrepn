import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Scalar limits for the normalized boundary coefficient -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Set Filter Topology

theorem slope_limit (f : ℝ → ℂ) (a c : ℂ) (hi : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) atTop (𝓝 0))
    (h : Tendsto (fun t : ℝ ↦ f t - (t : ℂ) * a - c) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * f t) atTop (𝓝 a) := by
  have H := (hi.mul (h.add_const c)).add_const a
  rw [zero_mul, zero_add] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp [ht'] <;> ring

theorem weighted_derivative (f : ℝ → ℂ) (a : ℂ) (t : ℝ) (h : HasDerivAt f a t) :
    HasDerivAt (fun x ↦ (Real.exp x : ℂ) * f x) ((Real.exp t : ℂ) * f t + (Real.exp t : ℂ) * a) t := by
  exact (Real.hasDerivAt_exp t).ofReal_comp.mul h

theorem integrate_diagonal (f : ℝ → ℂ) (h : ∀ t : ℝ, HasDerivAt f (-f t) t) (s : ℝ) :
    f s = (Real.exp (-s) : ℂ) * f 0 := by
  let g : ℝ → ℂ := fun t => (Real.exp t : ℂ) * f t
  have hg_def : g = fun t => (Real.exp t : ℂ) * f t := rfl
  have hg : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    rw [hg_def]
    convert (Real.hasDerivAt_exp t).ofReal_comp.mul (h t) using 1
    ring
  have hconst : g s = g 0 := by
    exact is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) s 0
  simp only [hg_def, Real.exp_zero, Complex.ofReal_one, one_mul] at hconst
  have hne : (Real.exp s : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'
  rw [Real.exp_neg, Complex.ofReal_inv, ← hconst, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end BMSZ.Theory.Paper.JAMS.RankTwo
