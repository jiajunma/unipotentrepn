import CombUnipotent.LeviExtension.InducedDeltaElement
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

/-- The determinant transfer supplies the exact Iwasawa modulus of the chart measure. -/
theorem levi_chart_iwasawa_modulus (B : Subgroup J) [MeasurableMul₂ B] (μ : Measure L) [SFinite μ] [μ.IsMulRightInvariant] (ν : Measure N) [ν.IsAddHaarMeasure] (q : L × N → B) (hq : Measurable q) (Z : N → N → N) (hr : ∀ a, MeasurePreserving (fun x => Z x a) ν ν) (δ : J → ℝ≥0) (C : B → N ≃ₗ[ℝ] N) (hd : ∀ p : B, δ p = leviDetFactor (C p)) (hc : ∀ p : B, ∃ (l : L) (a : N), ∀ x : L × N, q x * p = q (x.1 * l, Z ((C p).symm x.2) a)) : BMSZ.Analysis.OpenCell.Compact.Iwasawa.Modulus δ (leviChartMeasure μ ν q) := by
  intro p f hf
  exact levi_subgroup_test B μ ν q hq Z hr δ C hd hc p f hf

end BMSZ.Theory.LeviExtension
