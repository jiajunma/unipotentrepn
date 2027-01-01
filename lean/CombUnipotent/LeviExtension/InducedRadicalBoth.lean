import CombUnipotent.LeviExtension.InducedRadicalLeft
import CombUnipotent.LeviExtension.InducedRadicalRight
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

/-- The triangular layer preserves both translation laws. -/
theorem radical_layer_translations (μ : Measure X) [SFinite μ] (ν : Measure E) [SFinite ν] [ν.IsAddLeftInvariant] (B : X → X → X) (p : X → X → E) (hl : ∀ a, MeasurePreserving (B a) μ μ) (hr : ∀ a, MeasurePreserving (fun x => B x a) μ μ) (hp : Measurable (Function.uncurry p)) (a : X × E) : MeasurePreserving (radicalLayer B p a) (μ.prod ν) (μ.prod ν) ∧ MeasurePreserving (fun x => radicalLayer B p x a) (μ.prod ν) (μ.prod ν) := by
  refine ⟨radical_layer_left μ ν B p hl ?_ a, radical_layer_right μ ν B p hr ?_ a⟩
  · intro a'
    exact hp.comp (measurable_const.prodMk measurable_id)
  · intro a'
    exact hp.comp (measurable_id.prodMk measurable_const)

end BMSZ.Theory.LeviExtension
