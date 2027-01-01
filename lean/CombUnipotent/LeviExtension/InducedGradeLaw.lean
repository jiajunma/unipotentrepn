import CombUnipotent.LeviExtension.InducedGradeMultiply
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The additive radical layer maps to multiplication. -/
theorem radical_layer_matrix (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ u : Z, radicalGrade l 2 u.val) (a b : X × Z) : radicalMatrix (radicalLayer (fun x y : X => x + y) (radicalCorrection X Z hp) a b).1.val (radicalLayer (fun x y : X => x + y) (radicalCorrection X Z hp) a b).2.val = radicalMatrix a.1.val a.2.val * radicalMatrix b.1.val b.2.val := by
  change radicalMatrix (a.1.val + b.1.val)
      (a.2.val + radicalBracket a.1.val b.1.val + b.2.val) =
    radicalMatrix a.1.val a.2.val * radicalMatrix b.1.val b.2.val
  exact (radical_matrix_mul l hl a.1.val a.2.val b.1.val b.2.val
    (hx a.1) (hz a.2) (hx b.1) (hz b.2)).symm

end BMSZ.Theory.LeviExtension
