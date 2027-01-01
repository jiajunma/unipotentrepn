import CombUnipotent.LeviExtension.InducedDeltaChart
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

/-- Both translation identities give the determinant without a Haar assumption on the pushforward. -/
theorem levi_chart_character_of_coordinates [SecondCountableTopology P] [TopologicalSpace L] [BorelSpace L] [SecondCountableTopology L] (μ : Measure L) [SFinite μ] [μ.IsMulRightInvariant] [μ.IsHaarMeasure] (ν : Measure N) [ν.IsAddHaarMeasure] (q : L × N ≃ₜ P) (Z : N → N → N) (hr : ∀ a, MeasurePreserving (fun x => Z x a) ν ν) (hz : Measurable (Function.uncurry Z)) (hl : ∀ a, MeasurePreserving (Z a) ν ν) (hc : ∀ p : P, ∃ (l : L) (d : L → N), Measurable d ∧ ∀ x : L × N, p * q x = q (l * x.1, Z (d x.1) x.2)) (p : P) (l : L) (C : N ≃ₗ[ℝ] N) (a : N) (h : ∀ x : L × N, q x * p = q (x.1 * l, Z (C.symm x.2) a)) : modularCharacter p = leviDetFactor C := by
  have hm : (leviChartMeasure μ ν q).IsHaarMeasure :=
    levi_chart_haar μ ν q Z hz hl hc
  exact levi_chart_character μ ν q q.continuous.measurable Z hr hm p l C a h

end BMSZ.Theory.LeviExtension
