import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedShearChart
import CombUnipotent.LeviExtension.InducedShearLevi
import CombUnipotent.LeviExtension.InducedShearModel
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology

variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {κ ι H : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Group H]

/-- The full two-sided matrix action is diagonal action after shear. -/
theorem levi_frame_action (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ z : Z, radicalGrade l 2 z.val) (d s : Matrix κ κ ℂ) (hd : s * d = 1) (A : (X × Z) ≃ₗ[ℝ] (X × Z)) (ha : ∀ r : X × Z, (A r).1.val = leviSandwich d s r.1.val ∧ (A r).2.val = leviSandwich d s r.2.val) (a : X × Z) (J : Matrix κ κ ℂ) (hJ : d * radicalChart X Z a * J = 1) (r : X × Z) : d * radicalChart X Z a * radicalTangent X Z r * J = radicalTangent X Z ((A.toLinearMap.comp (radicalShear (radicalFullBracket X Z hp a.1))) r) := by
  let w := radicalShear (radicalFullBracket X Z hp a.1) r
  change d * radicalChart X Z a * radicalTangent X Z r * J =
    radicalTangent X Z (A w)
  calc
    d * radicalChart X Z a * radicalTangent X Z r * J =
        d * (radicalChart X Z a * radicalTangent X Z r) * J := by
          rw [mul_assoc d (radicalChart X Z a) (radicalTangent X Z r)]
    _ = d * (radicalTangent X Z w * radicalChart X Z a) * J := by
          rw [levi_frame_chart l hl X Z hp hx hz a r]
    _ = (d * radicalTangent X Z w) * radicalChart X Z a * J := by
          rw [← mul_assoc d (radicalTangent X Z w) (radicalChart X Z a)]
    _ = (radicalTangent X Z (A w) * d) * radicalChart X Z a * J := by
          rw [← levi_frame_levi X Z d s hd A ha w]
    _ = radicalTangent X Z (A w) * (d * radicalChart X Z a * J) := by
          simp only [mul_assoc]
    _ = radicalTangent X Z (A w) := by
          rw [hJ, mul_one]

end BMSZ.Theory.LeviExtension
