import CombUnipotent.LeviExtension.InducedRadicalModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal Topology

variable {X Y L N E P : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
  [Group L] [MeasurableSpace L] [MeasurableMul₂ L]
  [Group P] [MeasurableSpace P] [MeasurableMul₂ P]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N]

/-- An equivariant chart transports a scalar image identity. -/
theorem radical_chart_transport (μ : Measure X) (q : X → Y) (hq : Measurable q) (f : X → X) (hf : Measurable f) (g : Y → Y) (hg : Measurable g) (h : ∀ x, g (q x) = q (f x)) (c : ℝ≥0∞) (hs : μ.map f = c • μ) : (μ.map q).map g = c • μ.map q := by
  have hcomp : g ∘ q = q ∘ f := by
    funext x
    exact h x
  rw [Measure.map_map hg hq, hcomp, ← Measure.map_map hq hf, hs,
    Measure.map_smul c hq.aemeasurable]

end BMSZ.Theory.LeviExtension
