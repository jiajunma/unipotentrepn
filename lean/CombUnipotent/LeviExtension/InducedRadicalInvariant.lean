import CombUnipotent.LeviExtension.InducedRadicalChartLeft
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

/-- A full system of left coordinate identities gives a left invariant group measure. -/
theorem levi_chart_invariant (μ : Measure L) [SFinite μ] [μ.IsMulLeftInvariant] (ν : Measure N) [ν.IsAddHaarMeasure] (q : L × N → P) (hq : Measurable q) (Z : N → N → N) (hz : Measurable (Function.uncurry Z)) (hl : ∀ a, MeasurePreserving (Z a) ν ν) (hc : ∀ p : P, ∃ (l : L) (d : L → N), Measurable d ∧ ∀ x : L × N, p * q x = q (l * x.1, Z (d x.1) x.2)) : (leviChartMeasure μ ν q).IsMulLeftInvariant := by
  constructor
  intro p
  obtain ⟨l, d, hd, h⟩ := hc p
  exact levi_chart_left μ ν q hq Z hz hl p l d hd h

end BMSZ.Theory.LeviExtension
