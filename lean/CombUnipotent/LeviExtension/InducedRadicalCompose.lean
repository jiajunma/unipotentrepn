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

/-- A measure-preserving map after a change of scale preserves its factor. -/
theorem radical_scaled_composition (ν : Measure Y) (f g : Y → Y) (hf : Measurable f) (hg : MeasurePreserving g ν ν) (c : ℝ≥0∞) (hs : ν.map f = c • ν) : ν.map (g ∘ f) = c • ν := by
  rw [← Measure.map_map hg.measurable hf, hs, Measure.map_smul c hg.measurable.aemeasurable, hg.map_eq]

end BMSZ.Theory.LeviExtension
