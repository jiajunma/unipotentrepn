import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HOnePMatch
import CombUnipotent.CountingProof.HOneLBijective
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

/-- Signed transport carries the whole class onto the whole target class. -/
theorem signed_labelSpan_image [Fintype W] [Fintype W'] [Fintype L] [Fintype L'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (S : Resolution W L) (T : Resolution W' L') {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (i : L) : (twistLabel e (lengthCharacter cs) S T) '' {j : L | labelSpan (simpleBasis cs hb) S j = labelSpan (simpleBasis cs hb) S i} = {k : L' | labelSpan (simpleBasis cs' hb') T k = labelSpan (simpleBasis cs' hb') T (twistLabel e (lengthCharacter cs) S T i)} := by
  ext k
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (signed_labelSpan_eq cs cs' e f hs S T hb hb' j i).1 hj
  · intro hk
    obtain ⟨j, hj⟩ := (signed_label_bijective cs cs' e f hs S T).2 k
    refine ⟨j, ?_, hj⟩
    apply (signed_labelSpan_eq cs cs' e f hs S T hb hb' j i).2
    rw [hj]
    exact hk

end BMSZ.Counting.Hecke
