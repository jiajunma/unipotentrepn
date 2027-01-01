import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Subtracting the square extracts the skew part of the corner. -/
theorem radical_upper_skew_corner
    (s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ)
    (hS : ∀ a b, s (a * b) = s b * s a)
    (x h : Matrix κ κ ℂ)
    (hx : s x = -x)
    (hh : s h + h = x * x) :
    s (h - (2 : ℝ)⁻¹ • (x * x)) = -(h - (2 : ℝ)⁻¹ • (x * x)) := by
  simp only [map_sub, map_smul, hS x x, hx, neg_mul_neg]
  rw [← hh]
  module

end BMSZ.Theory.LeviExtension
