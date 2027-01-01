import CombUnipotent.LeviExtension.InducedFibreTonelli
import CombUnipotent.LeviExtension.InducedFibreTranslate
import CombUnipotent.LeviExtension.InducedFibreModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open scoped Classical ENNReal NNReal

variable {G H K Ω : Type} [Group G] [Group H] [Group K]
  [MeasurableSpace H] [MeasurableSpace K] [MeasurableMul H]
  [MeasurableMul₂ K] [MeasurableInv K]

/-- Fibre averaging preserves a weighted integral of an equivariant lift. -/
theorem compact_fibre_weighted (j : H →* K) (hj : Measurable j) (ν : Measure H) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] (μ : Measure K) [μ.IsMulLeftInvariant] [SFinite μ] (T : K → K) (ht : Measurable T) (w : K → ℝ≥0∞) (hw : Measurable w) (he : ∀ h : H, ∀ k : K, T (j h * k) = j h * T k) (hi : ∀ h : H, ∀ k : K, w (j h * k) = w k) (f : K → ℝ≥0∞) (hf : Measurable f) : (∫⁻ k, w k * compactFibreAverage j ν f (T k) ∂μ) = ∫⁻ k, w k * f (T k) ∂μ := by
  rw [compact_fibre_tonelli j hj ν μ T ht w hw f hf]
  simp_rw [compact_fibre_translate j hj μ T ht w hw he hi f hf]
  simp

end BMSZ.Theory.LeviExtension
