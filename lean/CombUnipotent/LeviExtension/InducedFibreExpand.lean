import CombUnipotent.LeviExtension.InducedFibreModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open scoped Classical ENNReal NNReal

variable {G H K Ω : Type} [Group G] [Group H] [Group K]
  [MeasurableSpace H] [MeasurableSpace K] [MeasurableMul H]
  [MeasurableMul₂ K] [MeasurableInv K]

/-- Expand the weighted average at one compact element. -/
theorem compact_fibre_expand (j : H →* K) (hj : Measurable j) (ν : Measure H) (f : K → ℝ≥0∞) (hf : Measurable f) (t : ℝ≥0∞) (k : K) : t * compactFibreAverage j ν f k = ∫⁻ h, t * f ((j h)⁻¹ * k) ∂ν := by
  unfold compactFibreAverage
  exact (lintegral_const_mul t (hf.comp ((hj.inv).mul_const k))).symm

end BMSZ.Theory.LeviExtension
