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

/-- A lower-layer dependent additive shift is measurable. -/
theorem radical_shift_measurable (t : X → E) (ht : Measurable t) :
    Measurable (Function.uncurry (fun x y => t x + y)) := by
  change Measurable (fun z : X × E => t z.1 + z.2)
  exact (ht.comp measurable_fst).add measurable_snd

end BMSZ.Theory.LeviExtension
