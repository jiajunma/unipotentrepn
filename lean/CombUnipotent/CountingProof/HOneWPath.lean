import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWReverse

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Reversal of a path of regular edges. -/
theorem longest_path [Fintype W] {b : W} (hb : cs.IsLongest b) (i j : W)
    (h : Wall.reach (doubleAction W) (simpleBasis cs hb) i j) :
    Wall.reach (doubleAction W) (simpleBasis cs hb) (b * j) (b * i) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h' ih =>
      exact Relation.ReflTransGen.head (longest_edge cs hb _ _ h') ih

end BMSZ.Counting.Hecke
