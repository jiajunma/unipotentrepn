import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The form transpose is also a right inverse. -/
theorem levi_diagonal_right (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) : d * s d = 1 := by exact mul_eq_one_comm.mpr hd.2.2

end BMSZ.Theory.LeviExtension
