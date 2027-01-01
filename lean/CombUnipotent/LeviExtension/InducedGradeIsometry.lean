import CombUnipotent.LeviExtension.InducedGradeTranspose
import CombUnipotent.LeviExtension.InducedGradeInverses
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The polynomial matrices preserve the form on both sides. -/
theorem radical_matrix_form (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hs : ∀ a b, s (a * b) = s b * s a) (h1 : s 1 = 1) (x u : Matrix κ κ ℂ) (hx : radicalSlice l 1 C s x) (hu : radicalSlice l 2 C s u)  : s (radicalMatrix x u) * radicalMatrix x u = 1 ∧ radicalMatrix x u * s (radicalMatrix x u) = 1 := by
  rw [radical_matrix_transpose l C s hs h1 x u hx hu]
  have h := radical_matrix_inverses l hl x u hx.1 hu.1
  exact ⟨h.2, h.1⟩

end BMSZ.Theory.LeviExtension
