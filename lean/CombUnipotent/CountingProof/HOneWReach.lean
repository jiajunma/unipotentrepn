import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWPath
import CombUnipotent.CountingProof.HOneDTranslate

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Reversal of reachability for the product representation. -/
theorem longest_reach_iff [Fintype W] {b : W} (hb : cs.IsLongest b) (i j : W) :
    Wall.reach (doubleAction W) (simpleBasis cs hb) i j ↔
      Wall.reach (doubleAction W) (simpleBasis cs hb) (b * j) (b * i) := by
  constructor
  · intro h
    exact longest_path cs hb i j h
  · intro h
    simpa only [longest_twice cs hb] using
      longest_path cs hb (b * j) (b * i) h

end BMSZ.Counting.Hecke
