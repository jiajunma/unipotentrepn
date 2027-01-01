import CombUnipotent.LeviExtension.InducedRadicalShift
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

/-- One triangular additive step preserves the product measure. -/
theorem radical_measure_step (μ : Measure X) [SFinite μ] (ν : Measure E) [SFinite ν] [ν.IsAddLeftInvariant] (f : X → X) (hf : MeasurePreserving f μ μ) (t : X → E) (ht : Measurable t) : MeasurePreserving (fun z : X × E => (f z.1, t z.1 + z.2)) (μ.prod ν) (μ.prod ν) := by
  refine hf.skew_product (g := fun x y => t x + y) (radical_shift_measurable t ht) ?_
  apply Filter.Eventually.of_forall
  intro x
  exact map_add_left_eq_self ν (t x)

end BMSZ.Theory.LeviExtension
