import CombUnipotent.Analysis.OpenCellCompactOrbitModel
import CombUnipotent.Analysis.OpenCellCompactIwasawaChange

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open scoped Classical ENNReal NNReal

variable {G H K Ω : Type} [Group G] [Group H] [Group K]
  [MeasurableSpace H] [MeasurableSpace K] [MeasurableMul H]
  [MeasurableMul₂ K] [MeasurableInv K]

/-- Average an arbitrary nonnegative test over the full compact fibre. -/
def compactFibreAverage (j : H →* K) (ν : Measure H) (f : K → ℝ≥0∞) (k : K) : ℝ≥0∞ :=
  ∫⁻ h, f ((j h)⁻¹ * k) ∂ν

end BMSZ.Theory.LeviExtension
