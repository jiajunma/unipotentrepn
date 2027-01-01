import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFactorUnique
import CombUnipotent.LeviExtension.InducedFactorChoose
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Basic
import CombUnipotent.LeviExtension.InducedHaarClosed

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory TopologicalSpace BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.OpenCell.Compact.Iwasawa BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- Compactness of the actual fibre. -/
theorem slice_fibre_compact [CompactSpace K] [T2Space Ω] (R : Flag Q p K.subtype δ) :
    CompactSpace (Q.comap K.subtype) := by
  apply isCompact_iff_compactSpace.mp
  exact (slice_fibre_closed R).isCompact

end BMSZ.Theory.LeviExtension
