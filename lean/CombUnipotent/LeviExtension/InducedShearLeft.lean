import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedGradeTruncate
import CombUnipotent.LeviExtension.InducedGradeCorner
import CombUnipotent.LeviExtension.InducedShearModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology

variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {κ ι H : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Group H]

/-- Multiplying a positive tangent by the chart keeps only the ordered product of degree one. -/
theorem levi_frame_left (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ z : Z, radicalGrade l 2 z.val) (x y : X) (u v : Z) : radicalMatrix x.val u.val * (y.val + v.val) = y.val + v.val + x.val * y.val := by
  unfold radicalMatrix
  rw [add_mul, one_mul, radical_grade_truncate l hl x.val (radicalCorner x.val u.val) y.val v.val (hx x) (radical_grade_corner l x.val u.val (hx x) (hz u)) (hx y) (hz v)]

end BMSZ.Theory.LeviExtension
