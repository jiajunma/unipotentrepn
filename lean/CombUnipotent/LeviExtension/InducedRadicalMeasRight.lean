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

/-- The right coordinate change is measurable. -/
theorem radical_levi_right_measurable (ν : Measure N) [ν.IsAddHaarMeasure] (Z : N → N → N) (hr : ∀ a, MeasurePreserving (fun x => Z x a) ν ν) (l : L) (C : N ≃ₗ[ℝ] N) (a : N) : Measurable (Prod.map (fun x : L => x * l) (fun y : N => Z (C.symm y) a)) := by
  exact (measurable_mul_const l).prodMap
    ((hr a).measurable.comp C.symm.toLinearMap.continuous_of_finiteDimensional.measurable)

end BMSZ.Theory.LeviExtension
