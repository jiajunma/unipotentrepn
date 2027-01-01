import CombUnipotent.LeviExtension.InducedRadicalMeasRight
import CombUnipotent.LeviExtension.InducedRadicalLeviRight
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

/-- Right translation on the chart measure has the forward real determinant factor. -/
theorem levi_chart_right (μ : Measure L) [SFinite μ] [μ.IsMulRightInvariant] (ν : Measure N) [ν.IsAddHaarMeasure] (q : L × N → P) (hq : Measurable q) (Z : N → N → N) (hr : ∀ a, MeasurePreserving (fun x => Z x a) ν ν) (p : P) (l : L) (C : N ≃ₗ[ℝ] N) (a : N) (hc : ∀ x : L × N, q x * p = q (x.1 * l, Z (C.symm x.2) a)) : (leviChartMeasure μ ν q).map (fun y => y * p) = radicalJacobian C • leviChartMeasure μ ν q := by
  unfold leviChartMeasure
  exact radical_chart_transport (μ.prod ν) q hq
    (Prod.map (fun x : L => x * l) (fun y : N => Z (C.symm y) a))
    (radical_levi_right_measurable ν Z hr l C a)
    (fun y : P => y * p) (measurable_mul_const p)
    (by
      intro x
      rcases x with ⟨xL, xN⟩
      exact hc (xL, xN))
    (radicalJacobian C)
    (radical_levi_right μ ν Z hr l C a)

end BMSZ.Theory.LeviExtension
