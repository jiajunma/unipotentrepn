import CombUnipotent.LeviExtension.InducedFibreUnfold
import CombUnipotent.LeviExtension.InducedFibreModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open scoped Classical ENNReal NNReal

variable {G H K Ω : Type} [Group G] [Group H] [Group K]
  [MeasurableSpace H] [MeasurableSpace K] [MeasurableMul H]
  [MeasurableMul₂ K] [MeasurableInv K]

/-- The full compact integral is unchanged by fibre averaging. -/
theorem compact_fibre_integral (j : H →* K) (hj : Measurable j) (ν : Measure H) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] (μ : Measure K) [μ.IsMulLeftInvariant] [SFinite μ] (f : K → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ k, compactFibreAverage j ν f k ∂μ) = ∫⁻ k, f k ∂μ := by
  simpa only [one_mul] using
    (compact_fibre_weighted j hj ν μ (fun k => k) measurable_id
      (fun _ => 1) measurable_const (fun h k => rfl) (fun h k => rfl) f hf)

end BMSZ.Theory.LeviExtension
