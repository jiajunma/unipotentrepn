import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Block extraction respects real scalars. -/
theorem levi_block_scalar (l : κ → ℤ) (j : ℤ) (r : ℝ) (p : Matrix κ κ ℂ) : leviBlock l j (r • p) = r • leviBlock l j p := by
  ext i k
  unfold leviBlock
  simp only [Matrix.of_apply, Matrix.smul_apply]
  by_cases h : l i - l k = j
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, smul_zero]

end BMSZ.Theory.LeviExtension
