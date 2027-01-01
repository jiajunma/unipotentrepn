import CombUnipotent.LeviExtension.InducedFibreModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open scoped Classical ENNReal NNReal

variable {G H K Ω : Type} [Group G] [Group H] [Group K]
  [MeasurableSpace H] [MeasurableSpace K] [MeasurableMul H]
  [MeasurableMul₂ K] [MeasurableInv K]

/-- Rewrite a weighted pushforward on nonnegative tests. -/
theorem compact_weighted_change (μ : Measure K) (T : K → K) (ht : Measurable T) (w : K → ℝ≥0∞) (hw : Measurable w) (f : K → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ k, f k ∂Measure.map T (μ.withDensity w)) = ∫⁻ k, w k * f (T k) ∂μ := by
  rw [lintegral_map hf ht]
  exact lintegral_withDensity_eq_lintegral_mul _ hw (g := fun k => f (T k)) (hf.comp ht)

end BMSZ.Theory.LeviExtension
