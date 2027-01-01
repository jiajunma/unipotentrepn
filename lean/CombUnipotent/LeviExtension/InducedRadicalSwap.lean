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

/-- Right translation is a shift depending only on lower coordinates. -/
theorem radical_layer_swap (B : X → X → X) (p : X → X → E) (a : X × E) (x : X × E) :
    radicalLayer B p x a = (B x.1 a.1, (p x.1 a.1 + a.2) + x.2) := by
  simp only [radicalLayer]
  apply Prod.ext
  · rfl
  · exact (add_assoc x.2 (p x.1 a.1) a.2).trans
      (add_comm x.2 (p x.1 a.1 + a.2))

end BMSZ.Theory.LeviExtension
