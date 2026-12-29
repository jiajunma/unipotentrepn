import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Flux and integration over a rotation period -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace

theorem norm_shear_derivative (f : ℝ → ℂ) (v : ℂ) (s x : ℝ)
    (hd : HasDerivAt f ((-Real.sin x * Real.cos x) • f s - (Real.sin x ^ 2) • v) s) :
    HasDerivAt (fun r ↦ ‖f r‖ ^ 2) (-2 * Real.sin x * Real.cos x * ‖f s‖ ^ 2 - Real.sin x ^ 2 * (2 * inner ℝ (f s) v)) s := by
  convert hd.norm_sq using 1
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

theorem constant_integral (f : ℝ → ℝ) (h : ∀ s, HasDerivAt f 0 s) (s : ℝ) :
    f s = f 0 := by exact is_const_of_deriv_eq_zero (fun t ↦ (h t).differentiableAt) (fun t ↦ (h t).deriv) s 0

end BMSZ.Theory.Paper.JAMS.RankTwo
