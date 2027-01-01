import CombUnipotent.LeviExtension.InducedDeltaCompare
import CombUnipotent.LeviExtension.InducedDeltaModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal NNReal Topology

variable {J L N P : Type} [Group J] [MeasurableSpace J]
  [Group L] [MeasurableSpace L] [MeasurableMul₂ L]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [LocallyCompactSpace P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N]

/-- The right chart identity identifies the intrinsic modular character. -/
theorem levi_chart_character [SecondCountableTopology P] (μ : Measure L) [SFinite μ] [μ.IsMulRightInvariant] (ν : Measure N) [ν.IsAddHaarMeasure] (q : L × N → P) (hq : Measurable q) (Z : N → N → N) (hr : ∀ a, MeasurePreserving (fun x => Z x a) ν ν) (hm : (leviChartMeasure μ ν q).IsHaarMeasure) (p : P) (l : L) (C : N ≃ₗ[ℝ] N) (a : N) (h : ∀ x : L × N, q x * p = q (x.1 * l, Z (C.symm x.2) a)) : modularCharacter p = leviDetFactor C := by
  letI : (leviChartMeasure μ ν q).IsHaarMeasure := hm
  apply levi_character_of_jacobian (leviChartMeasure μ ν q) p C
  exact levi_chart_right μ ν q hq Z hr p l C a h

end BMSZ.Theory.LeviExtension
