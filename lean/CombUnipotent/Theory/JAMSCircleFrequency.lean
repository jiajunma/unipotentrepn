import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Nonzero frequency and covariance for a continuous circle coefficient -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Set
open scoped Real

theorem character_sum (T : ℝ) [Fact (0 < T)] (n : ℤ) (s t : AddCircle T) :
    AddCircle.fourier n (s + t) = AddCircle.fourier n s * AddCircle.fourier n t := by
  simp only [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

end BMSZ.Theory.Paper.JAMS.RankTwo
