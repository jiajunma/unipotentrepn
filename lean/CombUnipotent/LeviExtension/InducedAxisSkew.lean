import CombUnipotent.LeviExtension.InducedAxisApply
import CombUnipotent.LeviExtension.InducedAxisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The conjugated skew matrix is skew. -/
theorem levi_action_skew (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hS : ∀ a b, s (a * b) = s b * s a) (d r : Matrix κ κ ℂ) (hd : s d = r) (hr : s r = d) (x : Matrix κ κ ℂ) (hx : s x = -x) : s (leviSandwich d r x) = -leviSandwich d r x := by
  simp only [levi_action_apply]
  rw [hS (d * x) r, hS d x, hx, hr, hd]
  simp only [neg_mul, mul_neg, mul_assoc]

end BMSZ.Theory.LeviExtension
