import CombUnipotent.LeviExtension.InducedGradeCorner
import CombUnipotent.LeviExtension.InducedGradeConjugate
import CombUnipotent.LeviExtension.InducedGradeIsometry
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Every pair of real skew coordinates gives an upper isometry. -/
theorem radical_upper_of_coordinates (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (x u : Matrix κ κ ℂ) (hx : radicalSlice l 1 C s x) (hu : radicalSlice l 2 C s u) :
    radicalUpper l C s (radicalMatrix x u) := by
  exact ⟨⟨x, radicalCorner x u, hx.1, radical_grade_corner l x u hx.1 hu.1, rfl⟩,
    radical_matrix_real l C s hC hc x u hx hu,
    (radical_matrix_form l hl C s hS hs x u hx hu).1⟩

end BMSZ.Theory.LeviExtension
