import CombUnipotent.LeviExtension.InducedFibreExpand
import CombUnipotent.LeviExtension.InducedFibreProduct
import CombUnipotent.LeviExtension.InducedFibreModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open scoped Classical ENNReal NNReal

variable {G H K Ω : Type} [Group G] [Group H] [Group K]
  [MeasurableSpace H] [MeasurableSpace K] [MeasurableMul H]
  [MeasurableMul₂ K] [MeasurableInv K]

/-- Interchanging the fibre integral with the weighted compact integral. -/
theorem compact_fibre_tonelli (j : H →* K) (hj : Measurable j) (ν : Measure H) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] (μ : Measure K) [μ.IsMulLeftInvariant] [SFinite μ] (T : K → K) (ht : Measurable T) (w : K → ℝ≥0∞) (hw : Measurable w) (f : K → ℝ≥0∞) (hf : Measurable f) : (∫⁻ k, w k * compactFibreAverage j ν f (T k) ∂μ) = ∫⁻ h, ∫⁻ k, w k * f ((j h)⁻¹ * T k) ∂μ ∂ν := by
  have hF : Measurable (fun z : K × H => w z.1 * f ((j z.2)⁻¹ * T z.1)) :=
    compact_fibre_product j hj T ht w hw f hf
  calc
    (∫⁻ k, w k * compactFibreAverage j ν f (T k) ∂μ) =
        ∫⁻ k, ∫⁻ h, w k * f ((j h)⁻¹ * T k) ∂ν ∂μ :=
      lintegral_congr fun k => compact_fibre_expand j hj ν f hf (w k) (T k)
    _ = ∫⁻ h, ∫⁻ k, w k * f ((j h)⁻¹ * T k) ∂μ ∂ν :=
      lintegral_lintegral_swap hF.aemeasurable

end BMSZ.Theory.LeviExtension
