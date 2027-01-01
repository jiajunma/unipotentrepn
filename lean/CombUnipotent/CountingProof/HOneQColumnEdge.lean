import CombUnipotent.CountingProof.HeckeCellCharacter

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Matrix criterion for a canonical edge. -/
theorem column_edge_iff [Fintype W] (i j : W) :
    Wall.edge (doubleAction W) (columnBasis cs) i j ↔
      ∃ p : W × W, regularEntry (columnBasis cs) p i j ≠ 0 := by
  unfold Wall.edge regularEntry
  exact Iff.rfl

end BMSZ.Counting.Hecke
