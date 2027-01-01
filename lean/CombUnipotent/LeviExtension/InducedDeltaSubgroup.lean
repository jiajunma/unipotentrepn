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

/-- The determinant prescription on the subgroup equals its modular character. -/
theorem levi_chart_subgroup_character [TopologicalSpace J] [IsTopologicalGroup J] [BorelSpace J] [T2Space J] [SecondCountableTopology J] (B : Subgroup J) [LocallyCompactSpace B] (μ : Measure L) [SFinite μ] [μ.IsMulRightInvariant] (ν : Measure N) [ν.IsAddHaarMeasure] (q : L × N → B) (hq : Measurable q) (Z : N → N → N) (hr : ∀ a, MeasurePreserving (fun x => Z x a) ν ν) (hm : (leviChartMeasure μ ν q).IsHaarMeasure) (δ : J → ℝ≥0) (C : B → N ≃ₗ[ℝ] N) (hd : ∀ p : B, δ p = leviDetFactor (C p)) (hc : ∀ p : B, ∃ (l : L) (a : N), ∀ x : L × N, q x * p = q (x.1 * l, Z ((C p).symm x.2) a)) : ∀ p : B, δ p = modularCharacter p := by
  letI : SecondCountableTopology B :=
    inferInstanceAs (SecondCountableTopology ↥(B : Set J))
  letI : MeasurableMul₂ B := inferInstance
  intro p
  obtain ⟨l, a, h⟩ := hc p
  rw [hd p]
  exact (levi_chart_character μ ν q hq Z hr hm p l (C p) a h).symm

end BMSZ.Theory.LeviExtension
