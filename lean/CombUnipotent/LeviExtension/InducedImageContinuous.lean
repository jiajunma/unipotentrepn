import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The real chart is continuous into matrix space. -/
theorem radical_chart_continuous (X Z : Submodule ℝ (Matrix κ κ ℂ)) : Continuous (radicalChart X Z) := by
  have hx : Continuous (fun a : X × Z => a.1.val) := by
    exact continuous_subtypeVal.comp continuous_fst
  have hz : Continuous (fun a : X × Z => a.2.val) := by
    exact continuous_subtypeVal.comp continuous_snd
  unfold radicalChart radicalMatrix radicalCorner
  have h1 : Continuous (fun _ : X × Z => (1 : Matrix κ κ ℂ)) := continuous_const
  exact h1.add (hx.add (hz.add ((hx.matrix_mul hx).const_smul ((2 : ℝ)⁻¹))))

end BMSZ.Theory.LeviExtension
