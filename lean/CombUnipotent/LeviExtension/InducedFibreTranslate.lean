import CombUnipotent.LeviExtension.InducedFibreModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open scoped Classical ENNReal NNReal

variable {G H K Ω : Type} [Group G] [Group H] [Group K]
  [MeasurableSpace H] [MeasurableSpace K] [MeasurableMul H]
  [MeasurableMul₂ K] [MeasurableInv K]

/-- Translating the lift does not affect the weighted test integral. -/
theorem compact_fibre_translate (j : H →* K) (hj : Measurable j) (μ : Measure K) [μ.IsMulLeftInvariant] [SFinite μ] (T : K → K) (ht : Measurable T) (w : K → ℝ≥0∞) (hw : Measurable w) (he : ∀ h : H, ∀ k : K, T (j h * k) = j h * T k) (hi : ∀ h : H, ∀ k : K, w (j h * k) = w k) (f : K → ℝ≥0∞) (hf : Measurable f) (h : H) : (∫⁻ k, w k * f ((j h)⁻¹ * T k) ∂μ) = ∫⁻ k, w k * f (T k) ∂μ := by
  have hF : Measurable (fun k : K => w k * f (T k)) := hw.mul (hf.comp ht)
  calc
    (∫⁻ k, w k * f ((j h)⁻¹ * T k) ∂μ) =
        ∫⁻ k, w ((j h)⁻¹ * k) * f (T ((j h)⁻¹ * k)) ∂μ := by
      apply lintegral_congr
      intro k
      rw [← map_inv j h, hi h⁻¹ k, he h⁻¹ k]
    _ = ∫⁻ k, w k * f (T k) ∂μ := by
      exact (measurePreserving_mul_left μ (j h)⁻¹).lintegral_comp hF

end BMSZ.Theory.LeviExtension
