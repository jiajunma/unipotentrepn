import CombUnipotent.CountingProof.HOneRiseDetect
import CombUnipotent.CountingProof.HOneUEqual
import CombUnipotent.CountingProof.HeckeDescents

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')
variable {L L' : Type}

/-- The cell of a transported label is unique as a set of vertices. -/
theorem dual_cell_label_unique [Fintype W] [Fintype W'] [Fintype L] [Fintype L'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (S : Resolution W L) (T : Resolution W' L') {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (o : W) (i : L) (hi : S.mult (rightCell (simpleBasis cs hb) o) i ≠ 0) (y : W') (hy : T.mult (rightCell (simpleBasis cs' hb') y) (twistLabel e (lengthCharacter cs) S T i) ≠ 0) : regularCell (simpleBasis cs' hb') y = regularCell (simpleBasis cs' hb') (e (b * o)) := by
  exact regularCell_eq (simpleBasis cs' hb') (dual_cell_of_label cs cs' e f hs S T hb hb' o i hi y hy)

end BMSZ.Counting.Hecke
