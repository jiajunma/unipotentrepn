import CombUnipotent.LeviExtension.InducedImageTransport
import CombUnipotent.LeviExtension.InducedImageShiftRight
import CombUnipotent.LeviExtension.InducedImageActionRight
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MatrixImage

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A chart matrix preserves the pushed measure by multiplication on the right. -/
theorem radical_chart_map_right (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ u : Z, radicalGrade l 2 u.val) [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace (Matrix κ κ ℂ)] [BorelSpace (Matrix κ κ ℂ)] (μ : Measure X) [SFinite μ] [μ.IsAddLeftInvariant] (ν : Measure Z) [SFinite ν] [ν.IsAddLeftInvariant] (a : X × Z)  : ((μ.prod ν).map (radicalChart X Z)).map (fun y => y * radicalChart X Z a) = ((μ.prod ν).map (radicalChart X Z)) := by
  have hk : Continuous (fun _ : Matrix κ κ ℂ => radicalChart X Z a) := continuous_const
  refine radical_chart_transport X Z μ ν
    (fun y => y * radicalChart X Z a)
    (continuous_id.matrix_mul hk).measurable a.1
    (fun x => a.2 + radicalCorrection X Z hp x a.1)
    (radical_chart_shift_right X Z hp a) ?_
  intro z
  exact radical_chart_action_right l hl X Z hp hx hz a z

end BMSZ.Theory.LeviExtension
