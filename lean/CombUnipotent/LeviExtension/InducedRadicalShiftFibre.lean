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

/-- A measurable varying shift gives a measurable fibre map. -/
theorem radical_levi_shift (Z : N → N → N) (hz : Measurable (Function.uncurry Z)) (d : L → N) (hd : Measurable d) : Measurable (Function.uncurry (fun l x => Z (d l) x)) := by
  exact hz.comp ((hd.comp measurable_fst).prodMk measurable_snd)

end BMSZ.Theory.LeviExtension
