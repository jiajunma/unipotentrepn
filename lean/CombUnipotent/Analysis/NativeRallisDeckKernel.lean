import CombUnipotent.Analysis.NativeRallisSourceHeight
import CombUnipotent.Analysis.OpenCellCompactRadicalCoverKernel

/-! # The central involution in the defining kernel -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two OpenCell OpenCell.Compact Filter Topology
open BMSZ.Analysis.Positive NativeCoordinates
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData)

include d in
theorem small :
    ∃ z : A.G, ∀ g : A.G, A.native.defining.data.rep g = 1 → g = 1 ∨ g = z := by
  let c := NativeCoordinates.coordinates (S := A) (standard A).e
  obtain ⟨z,hz⟩ := c.small d
  exact ⟨z,fun g h ↦ hz g ((c.kernel g).mpr h)⟩

include d in
theorem square {z : A.G} (h : A.native.defining.data.rep z = 1) : z*z = 1 :=
  (RadicalCover.square_eq (small d) (h.trans (map_one _).symm)).trans (one_mul _)

include d in
theorem central {z : A.G} (h : A.native.defining.data.rep z = 1) (g : A.G) : Commute z g :=
  RadicalCover.central (small d) h g

include d in
theorem unique {z g : A.G} (hz : A.native.defining.data.rep z = 1) (hn : z ≠ 1)
    (hg : A.native.defining.data.rep g = 1) (he : g ≠ 1) : g = z := by
  obtain ⟨t,ht⟩ := small d
  exact ((ht g hg).resolve_left he).trans ((ht z hz).resolve_left hn).symm

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
