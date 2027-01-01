import CombUnipotent.LeviExtension.InducedGradeTranspose
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Taking the skew part recovers the sum of the two coordinates linearly. -/
theorem radical_upper_linear_reading (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hs : s 1 = 1) (hS : ∀ a b, s (a * b) = s b * s a) (x u : Matrix κ κ ℂ) (hx : radicalSlice l 1 C s x) (hu : radicalSlice l 2 C s u) :
    (2 : ℝ)⁻¹ • (radicalMatrix x u - s (radicalMatrix x u)) = x + u := by
  rw [radical_matrix_transpose l C s hS hs x u hx hu]
  simp only [radicalMatrix, radicalCorner, neg_mul_neg]
  module

end BMSZ.Theory.LeviExtension
