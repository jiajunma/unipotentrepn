import CombUnipotent.LeviExtension.InducedRadicalChartRight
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

/-- The nonnegative test integral transforms by the same scalar. -/
theorem levi_chart_right_test (μ : Measure L) [SFinite μ] [μ.IsMulRightInvariant] (ν : Measure N) [ν.IsAddHaarMeasure] (q : L × N → P) (hq : Measurable q) (Z : N → N → N) (hr : ∀ a, MeasurePreserving (fun x => Z x a) ν ν) (p : P) (l : L) (C : N ≃ₗ[ℝ] N) (a : N) (hc : ∀ x : L × N, q x * p = q (x.1 * l, Z (C.symm x.2) a)) (f : P → ℝ≥0∞) (hf : Measurable f) : (∫⁻ y, f (y * p) ∂(leviChartMeasure μ ν q)) = radicalJacobian C * ∫⁻ y, f y ∂(leviChartMeasure μ ν q) := by
  rw [← lintegral_map hf (measurable_mul_const p),
    levi_chart_right μ ν q hq Z hr p l C a hc,
    lintegral_smul_measure, smul_eq_mul]

end BMSZ.Theory.LeviExtension
