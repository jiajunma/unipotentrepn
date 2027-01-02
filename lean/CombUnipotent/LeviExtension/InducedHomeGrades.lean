import CombUnipotent.LeviExtension.InducedLeviAdd
import CombUnipotent.LeviExtension.InducedLeviOwn
import CombUnipotent.LeviExtension.InducedLeviOther
import CombUnipotent.LeviExtension.InducedHomeModel
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Both grade components are recovered from their sum. -/
theorem levi_home_grades (l : κ → ℤ) (x z : Matrix κ κ ℂ) (hx : radicalGrade l 1 x) (hz : radicalGrade l 2 z) :
    leviBlock l 1 (x + z) = x ∧ leviBlock l 2 (x + z) = z := by
  constructor
  · rw [levi_block_add, levi_block_own l 1 x hx,
      levi_block_other l 1 2 (by decide) z hz, add_zero]
  · rw [levi_block_add, levi_block_other l 2 1 (by decide) x hx,
      levi_block_own l 2 z hz, zero_add]

end BMSZ.Theory.LeviExtension
