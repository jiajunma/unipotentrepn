import CombUnipotent.LeviExtension.InducedRadicalSwap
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

/-- Right translation extends to the next layer. -/
theorem radical_layer_right (μ : Measure X) [SFinite μ] (ν : Measure E) [SFinite ν] [ν.IsAddLeftInvariant] (B : X → X → X) (p : X → X → E) (hB : ∀ a, MeasurePreserving (fun x => B x a) μ μ) (hp : ∀ a, Measurable (fun x => p x a)) (a : X × E) : MeasurePreserving (fun x => radicalLayer B p x a) (μ.prod ν) (μ.prod ν) := by
  have heq : (fun x => radicalLayer B p x a) =
      (fun x : X × E => (B x.1 a.1, (p x.1 a.1 + a.2) + x.2)) := by
    funext x
    exact radical_layer_swap B p a x
  rw [heq]
  exact radical_measure_step μ ν (fun x => B x a.1) (hB a.1)
    (fun x => p x a.1 + a.2) ((hp a.1).add measurable_const)

end BMSZ.Theory.LeviExtension
