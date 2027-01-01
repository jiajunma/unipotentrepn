import CombUnipotent.LeviExtension.InducedFibreModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open scoped Classical ENNReal NNReal

variable {G H K Ω : Type} [Group G] [Group H] [Group K]
  [MeasurableSpace H] [MeasurableSpace K] [MeasurableMul H]
  [MeasurableMul₂ K] [MeasurableInv K]

/-- Joint measurability of the weighted lift. -/
theorem compact_fibre_product (j : H →* K) (hj : Measurable j) (T : K → K) (ht : Measurable T) (w : K → ℝ≥0∞) (hw : Measurable w) (f : K → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun z : K × H => w z.1 * f ((j z.2)⁻¹ * T z.1)) := by
  exact (hw.comp measurable_fst).mul
    (hf.comp (((hj.comp measurable_snd).inv).mul (ht.comp measurable_fst)))

end BMSZ.Theory.LeviExtension
