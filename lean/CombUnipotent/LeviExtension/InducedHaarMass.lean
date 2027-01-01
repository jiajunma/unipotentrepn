import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFactorUnique
import CombUnipotent.LeviExtension.InducedFactorChoose
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory TopologicalSpace BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.OpenCell.Compact.Iwasawa BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- Normalize Haar measure on the whole compact group. -/
theorem compact_fibre_probability {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [MeasurableSpace L] [BorelSpace L] [CompactSpace L] : ∃ ν : Measure L, ν.IsMulLeftInvariant ∧ IsProbabilityMeasure ν := by
  refine ⟨Measure.haarMeasure (⊤ : PositiveCompacts L), inferInstance, ?_⟩
  refine ⟨?_⟩
  simpa using (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts L)))

end BMSZ.Theory.LeviExtension
