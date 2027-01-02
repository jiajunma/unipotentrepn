import CombUnipotent.LeviExtension.InducedAxisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Evaluate the real linear matrix map. -/
theorem levi_action_apply (d r : Matrix κ κ ℂ) (x : Matrix κ κ ℂ) : leviSandwich d r x = d * x * r := by rfl

end BMSZ.Theory.LeviExtension
