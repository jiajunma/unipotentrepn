import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneLInverse
import CombUnipotent.CountingProof.HOneLCancel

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

/-- The inverse identification recovers each original label. -/
theorem signed_label_left [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i))
    (S : Resolution W L) (T : Resolution W' L') (i : L) :
    twistLabel e.symm (lengthCharacter cs') T S
      (twistLabel e (lengthCharacter cs) S T i) = i := by
  exact twistLabel_inverse e (lengthCharacter cs) S T (lengthCharacter cs')
    (fun g => identified_length_signs cs cs' e f hs g) i

end BMSZ.Counting.Hecke
