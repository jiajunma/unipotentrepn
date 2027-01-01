import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The left corner shift by both coordinates is measurable. -/
theorem radical_chart_shift_left (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] (a : X × Z) : Measurable (fun x : X => a.2 + radicalCorrection X Z hp a.1 x) := by
  apply Continuous.measurable
  have hk : Continuous (fun _ : X => a.1.val) := continuous_const
  have hx : Continuous (fun x : X => x.val) := continuous_subtypeVal
  have hd := (hk.matrix_mul hx).sub (hx.matrix_mul hk)
  have hc : Continuous (fun x : X => radicalCorrection X Z hp a.1 x) := by
    exact (hd.const_smul ((2 : ℝ)⁻¹)).subtype_mk (fun x => hp a.1 x)
  have ha : Continuous (fun _ : X => a.2) := continuous_const
  exact ha.add hc

end BMSZ.Theory.LeviExtension
