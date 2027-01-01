import CombUnipotent.LeviExtension.InducedFibreModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open scoped Classical ENNReal NNReal

variable {G H K Ω : Type} [Group G] [Group H] [Group K]
  [MeasurableSpace H] [MeasurableSpace K] [MeasurableMul H]
  [MeasurableMul₂ K] [MeasurableInv K]

/-- Joint measurability of the translated test. -/
theorem compact_fibre_joint (j : H →* K) (hj : Measurable j) (f : K → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun z : K × H => f ((j z.2)⁻¹ * z.1)) := by
  exact hf.comp (((hj.comp measurable_snd).inv).mul measurable_fst)

end BMSZ.Theory.LeviExtension
