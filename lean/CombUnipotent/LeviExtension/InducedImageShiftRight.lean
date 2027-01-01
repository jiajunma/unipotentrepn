import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The right corner shift by both coordinates is measurable. -/
theorem radical_chart_shift_right (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] (a : X × Z) :
    Measurable (fun x : X => a.2 + radicalCorrection X Z hp x a.1) := by
  apply Continuous.measurable
  have hk : Continuous (fun _ : X => a.1.val) := continuous_const
  have hx : Continuous (fun x : X => x.val) := continuous_subtypeVal
  have hd := (hx.matrix_mul hk).sub (hk.matrix_mul hx)
  have hc : Continuous (fun x : X =>
      (⟨(2 : ℝ)⁻¹ • (x.val * a.1.val - a.1.val * x.val), hp x a.1⟩ : Z)) :=
    (hd.const_smul ((2 : ℝ)⁻¹)).subtype_mk (fun x => hp x a.1)
  have hcorr : Continuous (fun x : X => radicalCorrection X Z hp x a.1) := hc
  exact continuous_const.add hcorr

end BMSZ.Theory.LeviExtension
