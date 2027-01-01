import CombUnipotent.LeviExtension.InducedRadicalShiftFibre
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

/-- Left multiplication in Levi-first coordinates preserves the product measure. -/
theorem radical_levi_left (μ : Measure L) [SFinite μ] [μ.IsMulLeftInvariant] (ν : Measure N) [ν.IsAddHaarMeasure] (Z : N → N → N) (hz : Measurable (Function.uncurry Z)) (hl : ∀ a, MeasurePreserving (Z a) ν ν) (l : L) (d : L → N) (hd : Measurable d) : MeasurePreserving (fun x : L × N => (l * x.1, Z (d x.1) x.2)) (μ.prod ν) (μ.prod ν) := by
  refine (measurePreserving_mul_left μ l).skew_product
    (g := fun k x => Z (d k) x) (radical_levi_shift Z hz d hd) ?_
  exact Filter.Eventually.of_forall fun k => (hl (d k)).map_eq

end BMSZ.Theory.LeviExtension
