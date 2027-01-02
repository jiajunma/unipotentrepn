import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Block reading kills a different grade. -/
theorem levi_block_other (l : κ → ℤ) (j : ℤ) (e : ℤ) (he : j ≠ e) (p : Matrix κ κ ℂ) (hp : radicalGrade l e p) : leviBlock l j p = 0 := by
  apply Matrix.ext
  intro i a
  change (if l i - l a = j then p i a else 0) = 0
  by_cases h : l i - l a = j
  · rw [if_pos h]
    exact hp i a (fun hie => he (h.symm.trans hie))
  · rw [if_neg h]

end BMSZ.Theory.LeviExtension
