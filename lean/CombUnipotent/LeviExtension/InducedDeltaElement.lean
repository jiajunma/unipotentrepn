import CombUnipotent.LeviExtension.InducedDeltaExtended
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

/-- The subgroup coordinate hypothesis controls a single nonnegative test. -/
theorem levi_subgroup_test (B : Subgroup J) [MeasurableMul₂ B] (μ : Measure L) [SFinite μ] [μ.IsMulRightInvariant] (ν : Measure N) [ν.IsAddHaarMeasure] (q : L × N → B) (hq : Measurable q) (Z : N → N → N) (hr : ∀ a, MeasurePreserving (fun x => Z x a) ν ν) (δ : J → ℝ≥0) (C : B → N ≃ₗ[ℝ] N) (hd : ∀ p : B, δ p = leviDetFactor (C p)) (hc : ∀ p : B, ∃ (l : L) (a : N), ∀ x : L × N, q x * p = q (x.1 * l, Z ((C p).symm x.2) a)) (p : B) (f : B → ℝ≥0∞) (hf : Measurable f) : (∫⁻ y, f (y * p) ∂(leviChartMeasure μ ν q)) = (δ p : ℝ≥0∞) * ∫⁻ y, f y ∂(leviChartMeasure μ ν q) := by
  obtain ⟨l, a, h⟩ := hc p
  rw [hd p, levi_det_extended]
  exact levi_chart_right_test μ ν q hq Z hr p l (C p) a h f hf

end BMSZ.Theory.LeviExtension
