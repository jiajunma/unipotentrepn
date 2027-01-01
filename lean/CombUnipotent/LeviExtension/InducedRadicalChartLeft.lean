import CombUnipotent.LeviExtension.InducedRadicalLeviLeft
import CombUnipotent.LeviExtension.InducedRadicalTransfer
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

/-- A left coordinate identity gives invariance at the specified parabolic element. -/
theorem levi_chart_left (μ : Measure L) [SFinite μ] [μ.IsMulLeftInvariant] (ν : Measure N) [ν.IsAddHaarMeasure] (q : L × N → P) (hq : Measurable q) (Z : N → N → N) (hz : Measurable (Function.uncurry Z)) (hl : ∀ a, MeasurePreserving (Z a) ν ν) (p : P) (l : L) (d : L → N) (hd : Measurable d) (hc : ∀ x : L × N, p * q x = q (l * x.1, Z (d x.1) x.2)) : (leviChartMeasure μ ν q).map (fun y => p * y) = leviChartMeasure μ ν q := by
  have hf := radical_levi_left μ ν Z hz hl l d hd
  have hmap := radical_chart_transport (μ.prod ν) q hq
    (fun x : L × N => (l * x.1, Z (d x.1) x.2)) hf.measurable
    (fun y : P => p * y) (measurable_const_mul p) hc (1 : ℝ≥0∞)
    (by simpa using hf.map_eq)
  simpa [leviChartMeasure] using hmap

end BMSZ.Theory.LeviExtension
