import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneQEdgeReverse

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A path reverses in the signed basis. -/
theorem transpose_path_back [Fintype W] {b : W} (hb : cs.IsLongest b) (i j : W)
    (h : Wall.reach (doubleAction W) (columnBasis cs) i j) :
    Wall.reach (doubleAction W) (simpleBasis cs hb) j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcd ih =>
      exact Relation.ReflTransGen.head ((transpose_edges cs hb _ _).mpr hcd) ih

end BMSZ.Counting.Hecke
