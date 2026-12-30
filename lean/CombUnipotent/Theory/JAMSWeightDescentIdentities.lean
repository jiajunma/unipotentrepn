import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! # The two outer intervals and descent of a dual weight -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Finset

theorem same_outer_interval {a t : ℝ} (ha : 1 ≤ a) (ht : a < t) (h : a ≤ |t - 1|) :
    a ≤ t - 1 := by rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - 1)] at h; exact h

theorem dual_product_nonzero {p q : ℕ} {r : ℝ} (h : ((max p q : ℕ) : ℝ) / 2 < r) {z : ℂ}
    (hz : z ≠ 0) :
    -(((r : ℂ) - p / 2) * ((r : ℂ) - q / 2) * z) ≠ 0 := by
  have hp : (p : ℝ) / 2 < r := by
    have hple : (p : ℝ) ≤ ((max p q : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left p q)
    linarith
  have hq : (q : ℝ) / 2 < r := by
    have hqle : (q : ℝ) ≤ ((max p q : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right p q)
    linarith
  apply neg_ne_zero.mpr
  apply mul_ne_zero
  · apply mul_ne_zero
    · have hc := Complex.ofReal_ne_zero.mpr (show r - (p : ℝ) / 2 ≠ 0 by linarith)
      push_cast at hc
      exact hc
    · have hc := Complex.ofReal_ne_zero.mpr (show r - (q : ℝ) / 2 ≠ 0 by linarith)
      push_cast at hc
      exact hc
  · exact hz

end BMSZ.Theory.Paper.JAMS.Minimal
