import CombUnipotent.LeviExtension.InducedGradeLaw
import CombUnipotent.LeviExtension.InducedGradeFaithful
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Associativity descends from matrix multiplication. -/
theorem radical_layer_associative (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ u : Z, radicalGrade l 2 u.val) (a b c : X × Z) : radicalLayer (fun x y : X => x + y) (radicalCorrection X Z hp) (radicalLayer (fun x y : X => x + y) (radicalCorrection X Z hp) a b) c = radicalLayer (fun x y : X => x + y) (radicalCorrection X Z hp) a (radicalLayer (fun x y : X => x + y) (radicalCorrection X Z hp) b c) := by
  apply radical_layer_injective l hl X Z hx hz
  dsimp only
  simp only [radical_layer_matrix l hl X Z hp hx hz]
  exact mul_assoc _ _ _

end BMSZ.Theory.LeviExtension
