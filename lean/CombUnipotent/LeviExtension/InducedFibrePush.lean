import CombUnipotent.LeviExtension.InducedFibreGiven
import CombUnipotent.LeviExtension.InducedFibreTransfer
import CombUnipotent.LeviExtension.InducedFibreModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open scoped Classical ENNReal NNReal

variable {G H K Ω : Type} [Group G] [Group H] [Group K]
  [MeasurableSpace H] [MeasurableSpace K] [MeasurableMul H]
  [MeasurableMul₂ K] [MeasurableInv K]

/-- Transfer the pushforward measure to the full equivariant lift. -/
theorem compact_fibre_push (j : H →* K) (hj : Measurable j) (ν : Measure H) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] (μ : Measure K) [μ.IsMulLeftInvariant] [SFinite μ] (T : K → K) (ht : Measurable T) (w : K → ℝ≥0∞) (hw : Measurable w) (he : ∀ h : H, ∀ k : K, T (j h * k) = j h * T k) (hi : ∀ h : H, ∀ k : K, w (j h * k) = w k) (B : K → K) (hb : Measurable B) (hs : ∀ k, T k * (B k)⁻¹ ∈ j.range) (hB : Measure.map B (μ.withDensity w) = μ) : Measure.map T (μ.withDensity w) = μ := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [compact_weighted_change μ T ht w hw f hf]
  exact compact_fibre_transfer j hj ν μ T ht w hw he hi B hb hs hB f hf

end BMSZ.Theory.LeviExtension
