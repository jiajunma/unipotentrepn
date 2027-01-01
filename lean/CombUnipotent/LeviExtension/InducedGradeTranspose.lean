import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Transpose realizes negation in the chart. -/
theorem radical_matrix_transpose (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hs : ∀ a b, s (a * b) = s b * s a) (h1 : s 1 = 1) (x u : Matrix κ κ ℂ) (hx : radicalSlice l 1 C s x) (hu : radicalSlice l 2 C s u) : s (radicalMatrix x u) = radicalMatrix (-x) (-u) := by
  simp only [radicalMatrix, radicalCorner, map_add, map_smul, h1, hs x x,
    hx.2.2, hu.2.2]

end BMSZ.Theory.LeviExtension
