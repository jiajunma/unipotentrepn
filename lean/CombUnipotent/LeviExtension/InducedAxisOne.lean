import CombUnipotent.LeviExtension.InducedAxisApply
import CombUnipotent.LeviExtension.InducedAxisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The sandwich fixes the identity. -/
theorem levi_action_one (d r : Matrix κ κ ℂ) (hd : d * r = 1) : leviSandwich d r 1 = 1 := by rw [levi_action_apply, mul_one, hd]

end BMSZ.Theory.LeviExtension
