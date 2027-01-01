import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWReverse
import CombUnipotent.CountingProof.HOneDTranslate

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Reversal of edges in both directions. -/
theorem longest_edge_iff [Fintype W] {b : W} (hb : cs.IsLongest b) (i j : W) :
    Wall.edge (doubleAction W) (simpleBasis cs hb) i j ↔
      Wall.edge (doubleAction W) (simpleBasis cs hb) (b * j) (b * i) := by
  constructor
  · exact longest_edge cs hb i j
  · intro h
    simpa only [longest_twice cs hb] using
      longest_edge cs hb (b * j) (b * i) h

end BMSZ.Counting.Hecke
