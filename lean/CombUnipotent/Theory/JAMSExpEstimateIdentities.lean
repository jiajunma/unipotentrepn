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

theorem pass_increment_to_limit (f : ℝ → ℂ) (c : ℂ) (h : Tendsto (fun n : ℕ ↦ f n) atTop (𝓝 c))
    (s A : ℝ) (he : ∀ t : ℝ, s ≤ t → ‖f s - f t‖ ≤ A) :
    ‖f s - c‖ ≤ A := by
  refine le_of_tendsto (((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ f s) atTop (𝓝 (f s))).sub h).norm) ?_
  exact ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop).eventually
    (eventually_ge_atTop s)).mono (fun n hn ↦ he n hn)

theorem weighted_shift (a c C t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ C * Real.exp (a * t)) :
    ‖(Real.exp (-c * t) : ℂ) * w‖ ≤ C * Real.exp ((a - c) * t) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (Real.exp_pos (-c * t)))]
  calc
    Real.exp (-c * t) * ‖w‖ ≤ Real.exp (-c * t) * (C * Real.exp (a * t)) :=
      mul_le_mul_of_nonneg_left hw (le_of_lt (Real.exp_pos (-c * t)))
    _ = C * Real.exp ((a - c) * t) := by
      rw [show (a - c) * t = -c * t + a * t by ring, Real.exp_add]
      ring

theorem affine_derivative (f g : ℝ → ℂ) (A : ℂ) (h : ∀ t, HasDerivAt f (g t) t) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f s - (s : ℂ) * A) (g t - A) t := by
  have hA : HasDerivAt (fun s : ℝ => (s : ℂ) * A) A t := by
    simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const A)
  exact (h t).sub hA

end BMSZ.Theory.Paper.JAMS.RankTwo
