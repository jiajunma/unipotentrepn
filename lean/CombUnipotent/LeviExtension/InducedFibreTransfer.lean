import CombUnipotent.LeviExtension.InducedFibreUnfold
import CombUnipotent.LeviExtension.InducedFibreSame
import CombUnipotent.LeviExtension.InducedFibreMeas
import CombUnipotent.LeviExtension.InducedFibreGiven
import CombUnipotent.LeviExtension.InducedFibreIdentity
import CombUnipotent.LeviExtension.InducedFibreModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open scoped Classical ENNReal NNReal

variable {G H K Ω : Type} [Group G] [Group H] [Group K]
  [MeasurableSpace H] [MeasurableSpace K] [MeasurableMul H]
  [MeasurableMul₂ K] [MeasurableInv K]

/-- All measurable tests obey the change of variables for the chosen lift. -/
theorem compact_fibre_transfer (j : H →* K) (hj : Measurable j) (ν : Measure H) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] (μ : Measure K) [μ.IsMulLeftInvariant] [SFinite μ] (T : K → K) (ht : Measurable T) (w : K → ℝ≥0∞) (hw : Measurable w) (he : ∀ h : H, ∀ k : K, T (j h * k) = j h * T k) (hi : ∀ h : H, ∀ k : K, w (j h * k) = w k) (B : K → K) (hb : Measurable B) (hs : ∀ k, T k * (B k)⁻¹ ∈ j.range) (hB : Measure.map B (μ.withDensity w) = μ) (f : K → ℝ≥0∞) (hf : Measurable f) : (∫⁻ k, w k * f (T k) ∂μ) = ∫⁻ k, f k ∂μ := by
  have hF : Measurable (compactFibreAverage j ν f) := compact_fibre_measurable j hj ν f hf
  calc
    (∫⁻ k, w k * f (T k) ∂μ) = ∫⁻ k, w k * compactFibreAverage j ν f (T k) ∂μ :=
      (compact_fibre_weighted j hj ν μ T ht w hw he hi f hf).symm
    _ = ∫⁻ k, w k * compactFibreAverage j ν f (B k) ∂μ := by
      apply lintegral_congr
      intro k
      rw [compact_fibre_same j hj ν f hf (T k) (B k) (hs k)]
    _ = ∫⁻ k, compactFibreAverage j ν f k ∂Measure.map B (μ.withDensity w) :=
      (compact_weighted_change μ B hb w hw (compactFibreAverage j ν f) hF).symm
    _ = ∫⁻ k, compactFibreAverage j ν f k ∂μ := by rw [hB]
    _ = ∫⁻ k, f k ∂μ := compact_fibre_integral j hj ν μ f hf

end BMSZ.Theory.LeviExtension
