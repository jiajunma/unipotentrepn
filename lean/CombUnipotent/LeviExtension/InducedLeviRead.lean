import CombUnipotent.LeviExtension.InducedLeviAdd
import CombUnipotent.LeviExtension.InducedLeviOwn
import CombUnipotent.LeviExtension.InducedLeviOther
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Diagonal extraction selects the grade zero summand. -/
theorem levi_read_diagonal (l : κ → ℤ) (d x h : Matrix κ κ ℂ) (hd : radicalGrade l 0 d) (hx : radicalGrade l 1 x) (hh : radicalGrade l 2 h) : leviBlock l 0 (d + (x + h)) = d := by
  rw [levi_block_add, levi_block_add]
  rw [levi_block_own l 0 d hd, levi_block_other l 0 1 (by decide) x hx,
    levi_block_other l 0 2 (by decide) h hh]
  simp only [add_zero]

end BMSZ.Theory.LeviExtension
