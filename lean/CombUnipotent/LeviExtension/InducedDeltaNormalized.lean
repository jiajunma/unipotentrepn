import CombUnipotent.LeviExtension.InducedDeltaSubgroup
import CombUnipotent.LeviExtension.InducedDeltaIntrinsic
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

/-- The chart with both translation laws supplies the modulus for every Haar choice. -/
theorem levi_chart_iwasawa_any_haar [TopologicalSpace J] [IsTopologicalGroup J] [BorelSpace J] [T2Space J] [SecondCountableTopology J] (B : Subgroup J) [LocallyCompactSpace B] [TopologicalSpace L] [BorelSpace L] [SecondCountableTopology L] (μ : Measure L) [SFinite μ] [μ.IsMulRightInvariant] [μ.IsHaarMeasure] (ν : Measure N) [ν.IsAddHaarMeasure] (q : L × N ≃ₜ B) (Z : N → N → N) (hr : ∀ a, MeasurePreserving (fun x => Z x a) ν ν) (hz : Measurable (Function.uncurry Z)) (hl : ∀ a, MeasurePreserving (Z a) ν ν) (hleft : ∀ p : B, ∃ (l : L) (d : L → N), Measurable d ∧ ∀ x : L × N, p * q x = q (l * x.1, Z (d x.1) x.2)) (δ : J → ℝ≥0) (C : B → N ≃ₗ[ℝ] N) (hd : ∀ p : B, δ p = leviDetFactor (C p)) (hc : ∀ p : B, ∃ (l : L) (a : N), ∀ x : L × N, q x * p = q (x.1 * l, Z ((C p).symm x.2) a)) (m : Measure B) [m.IsHaarMeasure] : BMSZ.Analysis.OpenCell.Compact.Iwasawa.Modulus δ m := by
  letI : SecondCountableTopology B :=
    inferInstanceAs (SecondCountableTopology ↥(B : Set J))
  have hm := levi_chart_haar μ ν q Z hz hl hleft
  exact levi_intrinsic_iwasawa_modulus B δ
    (levi_chart_subgroup_character B μ ν q q.continuous.measurable Z hr hm δ C hd hc) m

end BMSZ.Theory.LeviExtension
