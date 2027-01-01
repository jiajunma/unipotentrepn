import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HOneLOccurs
import CombUnipotent.CountingProof.HOneUEquality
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

/-- A specified transported occurrence determines the target cell. -/
theorem dual_cell_of_label [Fintype W] [Fintype W'] [Fintype L] [Fintype L'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (S : Resolution W L) (T : Resolution W' L') {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (o : W) (i : L) (hi : S.mult (rightCell (simpleBasis cs hb) o) i ≠ 0) (y : W') (hy : T.mult (rightCell (simpleBasis cs' hb') y) (twistLabel e (lengthCharacter cs) S T i) ≠ 0) : y ∈ regularCell (simpleBasis cs' hb') (e (b * o)) := by
  have hocc : T.mult (rightCell (simpleBasis cs' hb') (e (b * o)))
      (twistLabel e (lengthCharacter cs) S T i) ≠ 0 :=
    (signed_label_occurs cs cs' e f hs S T hb hb' o i).mp hi
  letI : (T.action (twistLabel e (lengthCharacter cs) S T i)).IsIrreducible :=
    T.simple (twistLabel e (lengthCharacter cs) S T i)
  have hj : cellMultiplicity (simpleBasis cs' hb') (e (b * o))
      (T.action (twistLabel e (lengthCharacter cs) S T i)) ≠ 0 := by
    rw [← cellMultiplicity_resolution T (simpleBasis cs' hb') (e (b * o))
      (twistLabel e (lengthCharacter cs) S T i)]
    exact hocc
  have hy' : cellMultiplicity (simpleBasis cs' hb') y
      (T.action (twistLabel e (lengthCharacter cs) S T i)) ≠ 0 := by
    rw [← cellMultiplicity_resolution T (simpleBasis cs' hb') y
      (twistLabel e (lengthCharacter cs) S T i)]
    exact hy
  rw [regularCell_of_occurrence (simpleBasis cs' hb')
    (T.action (twistLabel e (lengthCharacter cs) S T i)) (e (b * o)) hj]
  exact hy'

end BMSZ.Counting.Hecke
