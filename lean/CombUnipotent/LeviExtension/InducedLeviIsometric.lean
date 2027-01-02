import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The form equation descends to the remaining factor. -/
theorem levi_factor_isometry (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hS : ∀ a b, s (a * b) = s b * s a) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (y : Matrix κ κ ℂ) (hi : s (d * y) * (d * y) = 1) : s y * y = 1 := by
  rw [hS] at hi
  rw [mul_assoc (s y) (s d) (d * y), ← mul_assoc (s d) d y, hd.2.2, one_mul] at hi
  exact hi

end BMSZ.Theory.LeviExtension
