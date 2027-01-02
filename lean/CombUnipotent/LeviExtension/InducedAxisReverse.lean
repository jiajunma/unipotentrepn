import CombUnipotent.LeviExtension.InducedAxisApply
import CombUnipotent.LeviExtension.InducedAxisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The reverse sandwich is a left inverse. -/
theorem levi_action_reverse (d r : Matrix κ κ ℂ) (hr : r * d = 1) (x : Matrix κ κ ℂ) : leviSandwich r d (leviSandwich d r x) = x := by
  rw [levi_action_apply, levi_action_apply]
  calc
    r * (d * x * r) * d = (r * d) * x * (r * d) := by
      simp only [mul_assoc]
    _ = x := by rw [hr, one_mul, mul_one]

end BMSZ.Theory.LeviExtension
