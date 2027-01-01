import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFactorUnique
import CombUnipotent.LeviExtension.InducedFactorChoose
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Basic
import CombUnipotent.LeviExtension.InducedHaarGraph
import CombUnipotent.LeviExtension.InducedHaarRatioContinuous

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory TopologicalSpace BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.OpenCell.Compact.Iwasawa BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- A closed slice makes the compact selector continuous. -/
theorem slice_compact_continuous [IsTopologicalGroup G] [CompactSpace K] (S : Set G) (hu : ∀ s ∈ S, ∀ t ∈ S, s⁻¹ * t ∈ K → s = t) (hs : IsClosed S) (q : G → Q) (c : G → K) (hf : ∀ x, (q x : G) * (c x : G) = x) (hm : ∀ x, (q x : G) ∈ S) : Continuous c := by
  apply continuous_of_isClosed_graph
  rw [slice_graph S hu q c hf hm]
  exact hs.preimage slice_ratio_continuous

end BMSZ.Theory.LeviExtension
