import CombUnipotent.LeviExtension.InducedAxisApply
import CombUnipotent.LeviExtension.InducedAxisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The sandwich preserves multiplication with a left inverse. -/
theorem levi_action_multiply (d r : Matrix κ κ ℂ) (hr : r * d = 1) (x y : Matrix κ κ ℂ) :
    leviSandwich d r (x * y) = leviSandwich d r x * leviSandwich d r y := by
  simp only [levi_action_apply]
  have h : (d * x * r) * (d * y * r) = d * x * (r * d) * y * r := by
    simp only [mul_assoc]
  rw [h, hr, mul_one]
  simp only [mul_assoc]

end BMSZ.Theory.LeviExtension
