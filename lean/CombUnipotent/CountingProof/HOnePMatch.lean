import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HOnePReverse
import CombUnipotent.CountingProof.HeckePrincipal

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

/-- The signed label bijection preserves equality of spans in both directions. -/
theorem signed_labelSpan_eq [Fintype W] [Fintype W'] [Fintype L] [Fintype L']
    (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i))
    (S : Resolution W L) (T : Resolution W' L') {b : W}
    (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (i j : L) :
    labelSpan (simpleBasis cs hb) S i = labelSpan (simpleBasis cs hb) S j ↔
      labelSpan (simpleBasis cs' hb') T (twistLabel e (lengthCharacter cs) S T i) =
        labelSpan (simpleBasis cs' hb') T (twistLabel e (lengthCharacter cs) S T j) := by
  constructor
  · intro h
    apply le_antisymm
    · exact (signed_labelSpan_le cs cs' e f hs S T hb hb' i j).mp (le_of_eq h.symm)
    · exact (signed_labelSpan_le cs cs' e f hs S T hb hb' j i).mp (le_of_eq h)
  · intro h
    apply le_antisymm
    · exact (signed_labelSpan_le cs cs' e f hs S T hb hb' j i).mpr (le_of_eq h.symm)
    · exact (signed_labelSpan_le cs cs' e f hs S T hb hb' i j).mpr (le_of_eq h)

end BMSZ.Counting.Hecke
