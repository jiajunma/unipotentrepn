import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The product of a real diagonal isometry and an upper isometry has the two equations. -/
theorem levi_diagonal_product (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (y : Matrix κ κ ℂ) (hy : radicalUpper l C s y) : C (d * y) = d * y ∧ s (d * y) * (d * y) = 1 := by
  constructor
  · rw [hC, hd.2.1, hy.2.1]
  · calc
      s (d * y) * (d * y) = (s y * s d) * (d * y) := by rw [hS]
      _ = s y * ((s d * d) * y) := by simp only [mul_assoc]
      _ = s y * (1 * y) := by rw [hd.2.2]
      _ = s y * y := by rw [one_mul]
      _ = 1 := hy.2.2

end BMSZ.Theory.LeviExtension
