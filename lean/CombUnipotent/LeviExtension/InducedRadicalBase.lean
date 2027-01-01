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

/-- Either translation on the first additive layer preserves Haar measure. -/
theorem radical_additive_base (ν : Measure E) [SFinite ν] [ν.IsAddLeftInvariant] (a : E) :
    MeasurePreserving (fun x : E => a + x) ν ν ∧
      MeasurePreserving (fun x : E => x + a) ν ν := by
  refine ⟨measurePreserving_add_left ν a, ?_⟩
  simpa only [add_comm] using (measurePreserving_add_left ν a)

end BMSZ.Theory.LeviExtension
