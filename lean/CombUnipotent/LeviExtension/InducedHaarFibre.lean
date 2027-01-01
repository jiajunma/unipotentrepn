import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFactorUnique
import CombUnipotent.LeviExtension.InducedFactorChoose
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Basic
import CombUnipotent.LeviExtension.InducedHaarCompact
import CombUnipotent.LeviExtension.InducedHaarMass

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory TopologicalSpace BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.OpenCell.Compact.Iwasawa BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- The canonical compact intersection has an invariant probability. -/
theorem slice_fibre_probability [IsTopologicalGroup G] [CompactSpace K] [MeasurableSpace G]
    [BorelSpace G] [T2Space Ω] (R : Flag Q p K.subtype δ) :
    ∃ ν : Measure (Q.comap K.subtype), ν.IsMulLeftInvariant ∧ IsProbabilityMeasure ν := by
  letI : CompactSpace (Q.comap K.subtype) := slice_fibre_compact R
  exact compact_fibre_probability

end BMSZ.Theory.LeviExtension
