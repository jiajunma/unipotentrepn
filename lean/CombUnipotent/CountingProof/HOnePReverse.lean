import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HOnePIndex
import CombUnipotent.CountingProof.HOneLOrder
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

/-- The signed label bijection reverses inclusion of the actual principal spans. -/
theorem signed_labelSpan_le [Fintype W] [Fintype W'] [Fintype L] [Fintype L'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (S : Resolution W L) (T : Resolution W' L') {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (i j : L) : labelSpan (simpleBasis cs hb) S j ≤ labelSpan (simpleBasis cs hb) S i ↔ labelSpan (simpleBasis cs' hb') T (twistLabel e (lengthCharacter cs) S T i) ≤ labelSpan (simpleBasis cs' hb') T (twistLabel e (lengthCharacter cs) S T j) := by
  rw [labelSpan_le_iff (simpleBasis cs hb) S i j,
    labelSpan_le_iff (simpleBasis cs' hb') T
      (twistLabel e (lengthCharacter cs) S T j)
      (twistLabel e (lengthCharacter cs) S T i)]
  exact signed_label_order cs cs' e f hs S T hb hb' i j

end BMSZ.Counting.Hecke
