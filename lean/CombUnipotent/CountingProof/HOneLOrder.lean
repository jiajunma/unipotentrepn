import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneLForward
import CombUnipotent.CountingProof.HOneLBack

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {M : CoxeterMatrix B} {B' : Type u'} {M' : CoxeterMatrix B'}
variable {W W' : Type} [Group W] [Group W']
variable (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
variable {L L' : Type} [Fintype L] [Fintype L']
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Signed transport reverses the constituent order on resolution labels in both directions. -/
theorem signed_label_order [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (S : Resolution W L) (T : Resolution W' L') {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (i j : L) : ConstituentOrder (simpleBasis cs hb) (S.action i) (S.action j) ↔ ConstituentOrder (simpleBasis cs' hb') (T.action (twistLabel e (lengthCharacter cs) S T j)) (T.action (twistLabel e (lengthCharacter cs) S T i)) := by
  constructor
  · exact signed_label_forward cs cs' e f hs S T hb hb' i j
  · exact signed_label_backward cs cs' e f hs S T hb hb' i j

end BMSZ.Counting.Hecke
