import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Block extraction is additive. -/
theorem levi_block_add (l : κ → ℤ) (j : ℤ) (p : Matrix κ κ ℂ) (y : Matrix κ κ ℂ) : leviBlock l j (p + y) = leviBlock l j p + leviBlock l j y := by
  classical
  ext i k
  simp only [leviBlock, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp only [add_zero, zero_add]

end BMSZ.Theory.LeviExtension
