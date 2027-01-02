import CombUnipotent.LeviExtension.InducedAxisOne
import CombUnipotent.LeviExtension.InducedAxisMultiply
import CombUnipotent.LeviExtension.InducedAxisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Conjugation preserves the radical polynomial. -/
theorem levi_action_polynomial (d r : Matrix κ κ ℂ) (hr : r * d = 1) (hd : d * r = 1) (x u : Matrix κ κ ℂ) : leviSandwich d r (radicalMatrix x u) = radicalMatrix (leviSandwich d r x) (leviSandwich d r u) := by
  unfold radicalMatrix radicalCorner
  simp only [map_add, map_smul, levi_action_one d r hd, levi_action_multiply d r hr]

end BMSZ.Theory.LeviExtension
