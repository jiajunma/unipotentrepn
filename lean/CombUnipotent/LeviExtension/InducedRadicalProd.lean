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

/-- A change in one factor scales the entire product measure. -/
theorem radical_product_scale (μ : Measure X) (ν : Measure Y) [SFinite ν] (f : X → X) (hf : MeasurePreserving f μ μ) (g : Y → Y) (hg : Measurable g) (c : ℝ≥0∞) (hs : ν.map g = c • ν) : (μ.prod ν).map (Prod.map f g) = c • (μ.prod ν) := by
  rw [← Measure.map_prod_map μ ν hf.measurable hg, hf.map_eq, hs,
    Measure.prod_smul_right]

end BMSZ.Theory.LeviExtension
