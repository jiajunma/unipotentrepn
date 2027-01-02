import CombUnipotent.LeviExtension.InducedAxisMultiply
import CombUnipotent.LeviExtension.InducedAxisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The half commutator is preserved by conjugation. -/
theorem levi_action_bracket (d r : Matrix κ κ ℂ) (hr : r * d = 1) (x y : Matrix κ κ ℂ) :
    leviSandwich d r (radicalBracket x y) =
      radicalBracket (leviSandwich d r x) (leviSandwich d r y) := by
  unfold radicalBracket
  rw [map_smul, map_sub, levi_action_multiply d r hr x y,
    levi_action_multiply d r hr y x]

end BMSZ.Theory.LeviExtension
