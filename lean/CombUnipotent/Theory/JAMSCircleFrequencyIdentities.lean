import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Nonzero frequency and covariance for a continuous circle coefficient -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Set
open scoped Real

theorem translate_frequency (T : ℝ) [Fact (0 < T)] (n : ℤ) (s : AddCircle T)
    (f : AddCircle T → ℂ)
    (hc : ∀ t : AddCircle T, AddCircle.fourier (-n) t = AddCircle.fourier n s * AddCircle.fourier (-n) (s + t)) :
    AddCircle.fourierCoeff (fun t ↦ f (s + t)) n = AddCircle.fourier n s * AddCircle.fourierCoeff f n := by
  unfold AddCircle.fourierCoeff
  simp only [smul_eq_mul]
  rw [← integral_add_left_eq_self (μ := (@AddCircle.haarAddCircle T _)) (fun t ↦ AddCircle.fourier (-n) t * f t) s, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun t ↦ ?_)
  dsimp only
  rw [hc t, mul_assoc]

end BMSZ.Theory.Paper.JAMS.RankTwo
