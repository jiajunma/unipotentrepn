import CombUnipotent.LeviExtension.InducedGradeLaw
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Multiplication on the right acts by the stated additive shear. -/
theorem radical_chart_action_right (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ u : Z, radicalGrade l 2 u.val) (a : X × Z) (z : X × Z) : radicalChart X Z z * radicalChart X Z a = radicalChart X Z (a.1 + z.1, a.2 + radicalCorrection X Z hp z.1 a.1 + z.2) := by
  have hpair :
      radicalLayer (fun x y : X => x + y)
          (radicalCorrection X Z hp) z a =
        (a.1 + z.1,
          a.2 + radicalCorrection X Z hp z.1 a.1 + z.2) := by
    apply Prod.ext
    · change z.1 + a.1 = a.1 + z.1
      exact add_comm _ _
    · change z.2 + radicalCorrection X Z hp z.1 a.1 + a.2 =
        a.2 + radicalCorrection X Z hp z.1 a.1 + z.2
      abel
  have hmat :=
    (radical_layer_matrix l hl X Z hp hx hz z a).symm
  rw [hpair] at hmat
  exact hmat

end BMSZ.Theory.LeviExtension
