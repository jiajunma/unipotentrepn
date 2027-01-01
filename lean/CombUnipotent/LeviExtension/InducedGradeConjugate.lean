import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Conjugation fixes each chart matrix. -/
theorem radical_matrix_real (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : ∀ a b, C (a * b) = C a * C b) (h1 : C 1 = 1) (x u : Matrix κ κ ℂ) (hx : radicalSlice l 1 C s x) (hu : radicalSlice l 2 C s u) : C (radicalMatrix x u) = radicalMatrix x u := by
  have hxx : C (x * x) = x * x := by
    rw [hc, hx.2.1]
  simp only [radicalMatrix, radicalCorner, map_add, map_smul, h1, hx.2.1,
    hu.2.1, hxx]

end BMSZ.Theory.LeviExtension
