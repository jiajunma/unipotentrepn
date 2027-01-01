import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneLLeft
import CombUnipotent.CountingProof.HOneTSymm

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

/-- Every label on the second system is recovered in the other direction. -/
theorem signed_label_right [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (S : Resolution W L)
    (T : Resolution W' L') (j : L') :
    twistLabel e (lengthCharacter cs) S T
        (twistLabel e.symm (lengthCharacter cs') T S j) = j := by
  exact signed_label_left cs' cs e.symm f.symm
    (transport_symm_simple cs cs' e f hs) T S j

end BMSZ.Counting.Hecke
