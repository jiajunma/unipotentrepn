import CombUnipotent.LeviExtension.InducedFibreJoint
import CombUnipotent.LeviExtension.InducedFibreModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open scoped Classical ENNReal NNReal

variable {G H K Ω : Type} [Group G] [Group H] [Group K]
  [MeasurableSpace H] [MeasurableSpace K] [MeasurableMul H]
  [MeasurableMul₂ K] [MeasurableInv K]

/-- The fibre average is measurable. -/
theorem compact_fibre_measurable (j : H →* K) (hj : Measurable j) (ν : Measure H) [SFinite ν] (f : K → ℝ≥0∞) (hf : Measurable f) :
    Measurable (compactFibreAverage j ν f) := by
  change Measurable fun k => ∫⁻ h, f ((j h)⁻¹ * k) ∂ν
  exact (compact_fibre_joint j hj f hf).lintegral_prod_right'

end BMSZ.Theory.LeviExtension
