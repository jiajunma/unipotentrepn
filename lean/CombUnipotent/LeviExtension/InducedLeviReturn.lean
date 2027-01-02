import CombUnipotent.LeviExtension.InducedLeviRight
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Left multiplication by the diagonal recovers the input. -/
theorem levi_diagonal_return (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (p : Matrix κ κ ℂ) : d * (s d * p) = p := by
  rw [← mul_assoc, levi_diagonal_right l C s d hd, one_mul]

end BMSZ.Theory.LeviExtension
