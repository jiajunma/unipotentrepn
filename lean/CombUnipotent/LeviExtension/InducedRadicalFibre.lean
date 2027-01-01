import CombUnipotent.LeviExtension.InducedRadicalCompose
import CombUnipotent.LeviExtension.InducedRadicalDilation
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

/-- The final right translation costs no further factor. -/
theorem radical_fibre_scale (ν : Measure N) [ν.IsAddHaarMeasure] (Z : N → N → N) (hr : ∀ a, MeasurePreserving (fun x => Z x a) ν ν) (C : N ≃ₗ[ℝ] N) (a : N) : ν.map (fun x => Z (C.symm x) a) = radicalJacobian C • ν := by
  simpa only [Function.comp_def] using
    radical_scaled_composition ν C.symm (fun x => Z x a)
      C.symm.toLinearMap.continuous_of_finiteDimensional.measurable (hr a)
      (radicalJacobian C) (radical_inverse_measure ν C)

end BMSZ.Theory.LeviExtension
