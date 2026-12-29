import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The squared norm and ordered differences of a dominant weight -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Highest
open Finset

theorem weight_real {n : ℕ} (μ : Fin n → ℂ) (hz : ∑ i, μ i = 0)
    (hc : ∀ i j, (μ i).im = (μ j).im) (i : Fin n) :
    (μ i).im = 0 := by
  have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hnpos)
  have hmul : (n : ℝ) * (μ i).im = 0 := by
    calc
      (n : ℝ) * (μ i).im = ∑ _j : Fin n, (μ i).im := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ j : Fin n, (μ j).im := by
        exact Finset.sum_congr rfl (fun j _ => (hc j i).symm)
      _ = 0 := by
        simpa only [Complex.im_sum, Complex.zero_im] using congrArg Complex.im hz
  exact (mul_eq_zero.mp hmul).resolve_left hn

end BMSZ.Theory.Paper.JAMS.Highest
