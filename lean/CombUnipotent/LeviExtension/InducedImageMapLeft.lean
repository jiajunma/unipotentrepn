import CombUnipotent.LeviExtension.InducedImageTransport
import CombUnipotent.LeviExtension.InducedImageShiftLeft
import CombUnipotent.LeviExtension.InducedImageActionLeft
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MatrixImage

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A chart matrix preserves the pushed measure by multiplication on the left. -/
theorem radical_chart_map_left (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ u : Z, radicalGrade l 2 u.val) [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace (Matrix κ κ ℂ)] [BorelSpace (Matrix κ κ ℂ)] (μ : Measure X) [SFinite μ] [μ.IsAddLeftInvariant] (ν : Measure Z) [SFinite ν] [ν.IsAddLeftInvariant] (a : X × Z)  : ((μ.prod ν).map (radicalChart X Z)).map (fun y => radicalChart X Z a * y) = ((μ.prod ν).map (radicalChart X Z)) := by
  refine radical_chart_transport X Z μ ν (fun y => radicalChart X Z a * y)
    ((continuous_const.matrix_mul continuous_id).measurable) a.1
    (fun x => a.2 + radicalCorrection X Z hp a.1 x)
    (radical_chart_shift_left X Z hp a) ?_
  intro z
  exact radical_chart_action_left l hl X Z hp hx hz a z

end BMSZ.Theory.LeviExtension
