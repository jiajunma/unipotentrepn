import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedShearShift
import CombUnipotent.LeviExtension.InducedShearBracket
import CombUnipotent.LeviExtension.InducedShearLeft
import CombUnipotent.LeviExtension.InducedShearRight
import CombUnipotent.LeviExtension.InducedShearModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology

variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {κ ι H : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Group H]

/-- Conjugation by the radical chart acts by the full central shear. -/
theorem levi_frame_chart (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ z : Z, radicalGrade l 2 z.val) (a : X × Z) (r : X × Z) : radicalChart X Z a * radicalTangent X Z r = radicalTangent X Z (radicalShear (radicalFullBracket X Z hp a.1) r) * radicalChart X Z a := by
  rcases a with ⟨x, u⟩
  rcases r with ⟨y, v⟩
  rw [levi_frame_shift (radicalFullBracket X Z hp x) y v]
  change radicalMatrix x.val u.val * (y.val + v.val) =
    (y.val + (v + radicalFullBracket X Z hp x y).val) * radicalMatrix x.val u.val
  rw [levi_frame_left l hl X Z hx hz x y u v,
    levi_frame_right l hl X Z hx hz x y u (v + radicalFullBracket X Z hp x y),
    Submodule.coe_add, levi_frame_bracket X Z hp x y]
  abel

end BMSZ.Theory.LeviExtension
