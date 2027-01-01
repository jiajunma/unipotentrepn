import CombUnipotent.LeviExtension.InducedDeltaChart
import CombUnipotent.LeviExtension.InducedDeltaTransfer
import CombUnipotent.LeviExtension.InducedDeltaJacobian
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

/-- Every choice of Haar measure has the same right factor in this chart. -/
theorem levi_chart_any_haar [SecondCountableTopology P] (μ : Measure L) [SFinite μ] [μ.IsMulRightInvariant] (ν : Measure N) [ν.IsAddHaarMeasure] (q : L × N → P) (hq : Measurable q) (Z : N → N → N) (hr : ∀ a, MeasurePreserving (fun x => Z x a) ν ν) (hm : (leviChartMeasure μ ν q).IsHaarMeasure) (p : P) (l : L) (C : N ≃ₗ[ℝ] N) (a : N) (h : ∀ x : L × N, q x * p = q (x.1 * l, Z (C.symm x.2) a)) (m : Measure P) [m.IsHaarMeasure] : m.map (fun y => y * p) = radicalJacobian C • m := by
  rw [levi_character_map m p, levi_chart_character μ ν q hq Z hr hm p l C a h]
  exact (levi_measure_jacobian m C).symm

end BMSZ.Theory.LeviExtension
