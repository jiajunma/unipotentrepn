import CombUnipotent.LeviExtension.InducedRadicalStep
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

/-- Left translation extends to the next layer. -/
theorem radical_layer_left (μ : Measure X) [SFinite μ] (ν : Measure E) [SFinite ν] [ν.IsAddLeftInvariant] (B : X → X → X) (p : X → X → E) (hB : ∀ a, MeasurePreserving (B a) μ μ) (hp : ∀ a, Measurable (p a)) (a : X × E) : MeasurePreserving (radicalLayer B p a) (μ.prod ν) (μ.prod ν) := by
  exact radical_measure_step μ ν (B a.1) (hB a.1) (fun x => a.2 + p a.1 x)
    (measurable_const.add (hp a.1))

end BMSZ.Theory.LeviExtension
