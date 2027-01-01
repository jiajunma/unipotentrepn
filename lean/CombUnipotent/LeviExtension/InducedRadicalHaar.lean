import CombUnipotent.LeviExtension.InducedRadicalInvariant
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

/-- For a homeomorphic chart the transported left invariant measure is Haar. -/
theorem levi_chart_haar [TopologicalSpace L] [BorelSpace L] [SecondCountableTopology L] [TopologicalSpace P] [BorelSpace P] (μ : Measure L) [SFinite μ] [μ.IsHaarMeasure] (ν : Measure N) [ν.IsAddHaarMeasure] (q : L × N ≃ₜ P) (Z : N → N → N) (hz : Measurable (Function.uncurry Z)) (hl : ∀ a, MeasurePreserving (Z a) ν ν) (hc : ∀ p : P, ∃ (l : L) (d : L → N), Measurable d ∧ ∀ x : L × N, p * q x = q (l * x.1, Z (d x.1) x.2)) : (leviChartMeasure μ ν q).IsHaarMeasure := by
  refine { toIsMulLeftInvariant := levi_chart_invariant μ ν q q.continuous.measurable Z hz hl hc
           toIsFiniteMeasureOnCompacts := ?_
           open_pos := ?_ }
  · change IsFiniteMeasureOnCompacts ((μ.prod ν).map q)
    exact IsFiniteMeasureOnCompacts.map (μ.prod ν) q
  · intro U hU hne
    rw [leviChartMeasure, Measure.map_apply q.continuous.measurable hU.measurableSet]
    exact IsOpen.measure_ne_zero (μ := μ.prod ν) (hU.preimage q.continuous)
      (hne.preimage q.surjective)

end BMSZ.Theory.LeviExtension
