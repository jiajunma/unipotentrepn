import CombUnipotent.Symmetric.MarkedCircleCover
import CombUnipotent.Symmetric.MarkedMatrixCompact
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Measure

/-! # Transport of compact subgroup data to a line group -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Counting BMSZ.Counting.Symmetric.Marked
open MeasureTheory TopologicalSpace

theorem compact_source {H : Type} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [SecondCountableTopology H] (L : Subgroup H) (h : IsCompact (L : Set H)) :
    CompactSpace L ∧ T2Space L ∧ SecondCountableTopology L ∧ IsTopologicalGroup L := by
  exact ⟨isCompact_iff_compactSpace.mp h, inferInstance,
    (show SecondCountableTopology (L : Set H) from inferInstance), inferInstance⟩

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
