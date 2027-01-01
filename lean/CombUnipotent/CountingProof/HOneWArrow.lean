import CombUnipotent.CountingProof.HeckeCellBasis

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A coefficient witnesses an edge. -/
theorem simple_edge_iff [Fintype W] {b : W} (hb : cs.IsLongest b) (i j : W) :
    Wall.edge (doubleAction W) (simpleBasis cs hb) i j ↔
      ∃ p : W × W, regularEntry (simpleBasis cs hb) p i j ≠ 0 := by
  exact Iff.rfl

end BMSZ.Counting.Hecke
