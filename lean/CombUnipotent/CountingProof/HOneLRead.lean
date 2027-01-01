import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneLOrder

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

/-- Any two orders read on the actual regular occurrences are reversed by this bijection. -/
theorem signed_family_order [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (S : Resolution W L) (T : Resolution W' L') {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) {Ω Ω' : Type} [PartialOrder Ω] [PartialOrder Ω'] (q : L → Ω) (q' : L' → Ω') (h : ∀ i j, q i ≤ q j ↔ ConstituentOrder (simpleBasis cs hb) (S.action i) (S.action j)) (h' : ∀ i j, q' i ≤ q' j ↔ ConstituentOrder (simpleBasis cs' hb') (T.action i) (T.action j)) (i j : L) : q i ≤ q j ↔ q' (twistLabel e (lengthCharacter cs) S T j) ≤ q' (twistLabel e (lengthCharacter cs) S T i) := by
  exact (h i j).trans ((signed_label_order cs cs' e f hs S T hb hb' i j).trans
    (h' (twistLabel e (lengthCharacter cs) S T j)
      (twistLabel e (lengthCharacter cs) S T i)).symm)

end BMSZ.Counting.Hecke
